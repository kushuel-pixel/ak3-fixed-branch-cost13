from pathlib import Path
import json
p=Path(__file__).resolve().parent
m=json.loads((p/'manifest.json').read_text(encoding='utf-8-sig'))
ss=[x['suffix'] for x in m['shards']]
parts=[ss[i:i+27] for i in range(0,len(ss),27)]
def ls(a):
    return str(a)
bs=[x[0][-3:] for x in parts]
assert all(w[-3:]==b for x,b in zip(parts,bs) for w in x)
s='''import AK3Cap13CoverDepth
namespace AK3.Cost13.CoverOnly
open AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
'''
for i,(b,g) in enumerate(zip(bs,parts)):
    s+=f'def t{i} : List (List Int) := {ls(g)}\n'
    s+=f'theorem q{i} : leaves {ls(b)} 3 = t{i} := by decide +kernel\n'
s+=f'def shallow : List (List Int) := {ls(bs)}\n'
s+='theorem shallowOK : leaves [] 3 = shallow := by decide +kernel\n'
s+='def coverOrder : List (List Int) := '+' ++ '.join('t'+str(i) for i in range(len(bs)))+'\n'
s+='theorem coverChecked : leaves [] 6 = coverOrder := by\n'
s+='  rw [show (6 : Nat) = 3 + 3 from rfl, leaves_depth_split, shallowOK]\n'
s+="  simp only [shallow,coverOrder,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,"+','.join('q'+str(i) for i in range(len(bs)))+"]\n"
s+='#print axioms coverChecked\nend AK3.Cost13.CoverOnly\n'
(p/'AK3Cap13CoverChecked.lean').write_text(s,encoding='utf8')

