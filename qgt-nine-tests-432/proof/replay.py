"""Run small checks by default, or also recompute the two exclusions with --full."""
from pathlib import Path
import subprocess as sp,sys,tempfile,os
if not __debug__:raise RuntimeError('Do not disable Python assertions')
base=Path(__file__).resolve().parent
os.chdir(base)
def run(*args,**kw):
 print('Running',*args,flush=True)
 sp.run(args,check=True,**kw)
def upper(path):
 rows=[tuple(map(int,s.split()[1:])) for s in Path(path).read_text().splitlines()]
 expected={(433,a,x,0) for a,u in enumerate([198,206,214,225,231]) for x in range(433-u,u+1)}
 assert len(rows)==len(expected)==48 and set(rows)==expected
 print('All 48 allocations rejected in',path,flush=True)
run(sys.executable,'verifymore.py','432')
run(sys.executable,'check_partition.py','432')
run(sys.executable,'verifytable.py')
upper('upper433.log')
if '--full' in sys.argv:
 with tempfile.TemporaryDirectory() as td:
  t=Path(td)
  for name in ('table','upper433'):
   exe=t/name
   run('g++','-std=c++17','-O3',name+'.cpp','-o',str(exe))
   with (t/(name+'.moves')).open('w') as out,(t/(name+'.log')).open('w') as log:
    run(str(exe),stdout=out,stderr=log)
   if name=='table':
    assert (t/'table.log').read_text()==Path('table.log').read_text()
    run(sys.executable,'verifytable.py',str(t/'table.moves'))
   else:upper(t/'upper433.log')
 print('Full recomputation passed.')
else: print('Quick checks passed. Use --full to recompute exclusions.')
