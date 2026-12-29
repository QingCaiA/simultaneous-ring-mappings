from pathlib import Path
import json
from check import tables
for q in [3,5,7]:
 t=json.loads(Path(f'cert{q}.json').read_bytes())
 if tables(q,' '.join(map(str,t['s'])))!=t:raise ValueError('table')
 text=Path(f'Lean/Gap{q}.lean').read_text(encoding='utf8')
 w=(q**4).bit_length()
 if 'def vals : ℕ := '+hex(sum(x<<(i*w) for i,x in enumerate(t['F'])))+'\n' not in text:raise ValueError('Lean F')
print('PASS')
