const types=["10,12,18","10,12,17","10,12,18,25","10,12,17,22","10,12,17,18","10,12,18,21","10,13,17,22","10,13,19,22,24"].map(s=>s.split(",").map(Number));
const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
const inds=(x,k)=>Array.from({length:k},(_,i)=>i).filter(i=>x>>i&1);
const pairs=(E)=>E.filter(t=>pc(t)===2);
function path(E,k,edge){
 const adj=Array.from({length:k},()=>[]);
 for(let t of pairs(E)){let [u,v]=inds(t,k);adj[u].push(v);adj[v].push(u)}
 let [u,v]=inds(edge,k),seen=new Set([u]),Q=[u];
 for(let i=0;i<Q.length;i++)for(let x of adj[Q[i]])if(!seen.has(x)){seen.add(x);Q.push(x)}
 if(Q.some(x=>adj[x].length>2))throw Error("not a path");
 let end=Q.find(x=>adj[x].length===1),P=[end],prev=-1;
 while(true){let z=adj[P.at(-1)].find(x=>x!==prev);if(z===undefined)break;prev=P.at(-1);P.push(z);if(P.length>Q.length)throw Error("cycle")}
 if(P.length!==Q.length)throw Error("bad path");
 return P;
}
function impossible(E,F,k,l,a,b,rev){
 let p=inds(a,k),q=inds(b,l);if(rev)p.reverse();
 const P=path(E,k,a),Q=path(F,l,b);
 // Label the shared q[0] / p[0] exponent 0, the other exponent 1.
 const ep=(R,u,v)=>R.map((_,i)=>(i-R.indexOf(u))*(R.indexOf(v)-R.indexOf(u)));
 const S=ep(P,p[0],p[1]),T=ep(Q,q[0],q[1]);
 if(!S.includes(0)||!S.includes(1)||!T.includes(0)||!T.includes(1))throw Error("shared edge");
 return S.filter(t=>T.includes(t)).length>2;
}
function bound(E,F,k,l,a,b,rev){
 let p=inds(a,k),q=inds(b,l);if(rev)p.reverse();
 let next=k;const mp=Array.from({length:l},(_,i)=>q.includes(i)?p[q.indexOf(i)]:next++),trans=x=>mp.reduce((m,v,j)=>m|(((x>>j)&1)<<v),0);
 const H=F.map(trans),Am=(1<<k)-1,Bm=trans((1<<l)-1);
 let W=[];for(let x=0;x<(1<<next);x++)if(E.some(t=>(x&t)===t)&&H.some(t=>(x&t)===t))W.push(x);
 const conflict=(x,y)=>{const z=x&y;return ((z&Am)===z||(z&Bm)===z)&&!E.some(t=>(z&t)===t)&&!H.some(t=>(z&t)===t)};
 const M=Array(W.length).fill(-1),edges=W.map(x=>W.flatMap((y,j)=>conflict(x,y)?[j]:[]));
 function dfs(i,seen){for(let j of edges[i]){if(seen[j])continue;seen[j]=1;if(M[j]<0||dfs(M[j],seen)){M[j]=i;return true}}return false}
 for(let i=0;i<W.length;i++)dfs(i,[]);
 const P=M.flatMap((i,j)=>i<0?[]:[[W[i],W[j]]]);
 if(new Set(P.map(p=>p[0])).size!==P.length||new Set(P.map(p=>p[1])).size!==P.length||P.some(([x,y])=>!conflict(x,y)))throw Error("invalid matching");
 return 2*W.length-P.length;
}
let count55=0,pass55=0,impossible55=0,count45=0,pass45=0,impossible45=0;
for(let i=0;i<types.length;i++)for(let j=i;j<types.length;j++){
 const E=types[i],F=types[j];for(let a of pairs(E))for(let b of pairs(F))for(let rev of [0,1]){
  count55++;let c=bound(E,F,5,5,a,b,rev);if(c<=128)pass55++;else if(impossible(E,F,5,5,a,b,rev))impossible55++;else throw Error("unhandled 5+5 "+[i,j,a,b,rev,c])
 }
}
for(let F of types)for(let a of [3,6,12])for(let b of pairs(F))for(let rev of [0,1]){
 count45++;let E=[3,6,12],c=bound(E,F,4,5,a,b,rev);if(c<=64)pass45++;else if(impossible(E,F,4,5,a,b,rev))impossible45++;else throw Error("unhandled 4+5 "+[a,b,rev,c])
}
console.log({count55,pass55,impossible55,count45,pass45,impossible45});