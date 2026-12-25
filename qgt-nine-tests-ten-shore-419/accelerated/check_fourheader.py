import json,re
S={(int(r),*(a for a,b in sorted(B)),*(b for a,b in sorted(B))) for r,L in json.load(open('fourcut_bad.json')).items()for B in L}
H={tuple(map(int,x.split(','))) for x in re.findall(r'\{([0-9,]+)\}',open('fourcut_data.h').read()) if len(x.split(','))==9}
assert len(S)==1791 and S==H
print('PASS',len(H),'quadruple header entries match checked certificates')
