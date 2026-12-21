from pathlib import Path
import hashlib
p = Path(__file__).with_name("upper.log")
rows = [tuple(map(int, r.split()[1:])) for r in p.read_text().splitlines() if r.strip()]
expected = {(433,a,x,0) for a,u in [(3,225),(4,231)] for x in range(433-u,u+1)}
assert len(rows) == len(set(rows)) == len(expected) == 48 and set(rows) == expected
assert hashlib.sha256(p.read_bytes()).hexdigest() == "038203d7ccf142fc655c1fc110652af09d68afedfcc854dd4e725f855b68e2ad"
print("All 48 distinct expected upper opening verdicts are 0; exact saved log SHA-256 matches.")
