const pc = x => x.toString(2).replace(/0/g,"").length;
const inds = t => [0,1,2,3,4].filter(i=>t>>i&1);
let masks=[]; for(let i=1;i<32;i++) if([2,3].includes(pc(i))) masks.push(i);
function cap(E){
  let W=[]; for(let i=0;i<32;i++) if(E.some(t=>(i&t)==t)) W.push(i);
  let M=Array(W.length).fill(-1);
  function dfs(i,seen){
    for(let j=0;j<W.length;j++) if(!seen[j]&&!E.some(t=>(W[i]&W[j]&t)==t)){
      seen[j]=1;if(M[j]<0||dfs(M[j],seen)){M[j]=i;return true}
    }return false;
  }
  let m=0; for(let i=0;i<W.length;i++)if(dfs(i,[]))m++;
  return 2*W.length-m;
}
function rank(A,n){
 let B=A.map(a=>a.map(BigInt)),r=0;
 for(let c=0;c<n&&r<B.length;c++){
  let i=B.findIndex((a,i)=>i>=r&&a[c]!==0n);if(i<0)continue;
  [B[i],B[r]]=[B[r],B[i]];
  for(let j=r+1;j<B.length;j++)if(B[j][c]){
   let a=B[j][c],b=B[r][c];B[j]=B[j].map((v,k)=>b*v-a*B[r][k]);
  }r++;
 }return r;
}
function eq(t){
 let is=inds(t),k=is.pop(),a=[0,0,0,0,0];
 for(let j=0;j<=k;j++)a[j]=-1;
 for(let i of (is.length===1?[is[0],is[0]]:is))
  for(let j=0;j<=i;j++)a[j]++;
 return a;
}
function det(A){
 if(!A.length)return 1n;
 return A[0].reduce((s,x,j)=>s+BigInt(x)*(j%2?-1n:1n)*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n)
}
function positiveCone(A){
 let covered=0;
 for(let s=1;s<32;s++){
  let S=inds(s),k=S.length,B=A.map(a=>S.map(i=>a[i]));
  if(rank(B,k)!==k-1)continue;
  let rows=[];for(let b of B)if(rank([...rows,b],k)>rows.length)rows.push(b);
  let cof=S.map((_,j)=>(j%2?-1n:1n)*det(rows.map(r=>r.filter((_,i)=>j!==i))));
  if(cof.every(x=>x>0n)||cof.every(x=>x<0n))covered|=s;
 }return covered===31;
}
let count=0,pass=0,fail=0,feas={};
for(let e=1;e<(1<<20);e++){
 let E=[];for(let i=0;i<20;i++)if(e>>i&1)E.push(masks[i]);
 let indeg=Array(5).fill(0),outdeg=Array(5).fill(0),valid=true;
 for(let t of E){
  let a=inds(t);
  if(a.length===2){if(++outdeg[a[0]]>1||++indeg[a[1]]>1){valid=false;break;}}
  else if(E.some(s=>s!==t&&(s&t)==s)){valid=false;break;}
 }
 if(!valid)continue;
 for(let k=2;k<5;k++){
  let pairs=E.filter(t=>(t>>k)==1&&pc(t)===3).map(t=>inds(t).slice(0,2));
  if(pairs.some((p,i)=>pairs.slice(i+1).some(q=>(p[0]<=q[0]&&p[1]<=q[1])||(q[0]<=p[0]&&q[1]<=p[1]))))valid=false;
 }
 if(!valid)continue;
 count++;let c=cap(E);
 if(c<=16){pass++;continue;}
 fail++;if(E.filter(t=>pc(t)===2).length<2)throw Error("small-doubling exception");
 let A=E.map(eq),r=rank(A,5),ok=true;
 for(let t of masks){
  if(E.some(e=>(e&t)==e))continue;
  if(rank([...A,eq(t)],5)===r){ok=false;break;}
 }
 if(ok&&positiveCone(A))feas[E.join(",")]=c;
}
const witnesses={"3,6,12":[1,2,4,8,11],"3,6,20":[2,4,8,9,16],"3,10,20":[2,4,7,8,14],"5,10,20":[3,4,6,8,12],"3,6,13,20":[1,2,4,5,8],"3,10,13,20":[1,2,3,4,6],"3,6,24":[1,2,4,6,12],"3,10,24":[2,4,5,8,16],"5,10,24":[2,3,4,6,12],"3,12,24":[1,2,3,6,12],"5,12,24":[2,3,4,8,16],"6,12,24":[1,3,6,12,24],"3,6,12,24":[1,2,4,8,16],"3,6,13,24":[1,2,4,5,10],"3,10,13,24":[1,2,3,4,8],"3,6,12,25":[1,2,4,8,9],"3,6,20,25":[1,2,4,7,8],"3,10,20,25":[2,4,5,8,10],"5,10,20,25":[2,3,4,6,8],"3,14,20,25":[1,2,3,5,6],"3,10,13,22,25":[1,2,3,4,5],"3,6,12,26":[1,2,4,8,10],"3,6,20,26":[1,2,4,6,8]};
function supports(A){
 let E=[];
 for(let t of masks){
  let I=inds(t),k=I.pop(),i=I[0],j=I.at(-1);
  if(A[i]+A[j]===A[k]&&!E.some(s=>(s&t)==s))E.push(t);
 }
 // Numeric mask order always places a proper subset before its superset.
 return E.join(",");
}
if(count!==666||pass!==523||fail!==143||Object.keys(feas).length!==23)throw Error("counts");
for(let [key,A] of Object.entries(witnesses))if(!feas[key]||supports(A)!==key)throw Error("witness");
if(Object.keys(witnesses).length!==Object.keys(feas).length)throw Error("list");
console.log({count,pass,fail,feas});
// Relabel the 23 realizable patterns to confirm the eight abstract types.
function permutations(xs){return xs.length?xs.flatMap((x,i)=>permutations(xs.filter((_,j)=>j!==i)).map(p=>[x,...p])):[[]]}
const perms=permutations([0,1,2,3,4]);
const canonical=E=>perms.map(p=>E.map(t=>p.reduce((m,v,j)=>m|(((t>>j)&1)<<v),0)).sort((a,b)=>a-b).join(",")).sort()[0];
const actualTypes=[...new Set(Object.keys(feas).map(s=>canonical(s.split(",").map(Number))))].sort();
const wantedTypes=["10,12,18","10,12,17","10,12,18,25","10,12,17,22","10,12,17,18","10,12,18,21","10,13,17,22","10,13,19,22,24"].sort();
if(JSON.stringify(actualTypes)!==JSON.stringify(wantedTypes))throw Error("canonical patterns");
console.log("Verified eight support isomorphism classes:",actualTypes);
