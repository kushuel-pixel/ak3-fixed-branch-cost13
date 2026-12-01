import AK3LabelReplay
namespace AK3.LabelReplay
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
private def c0 : List Atom := [Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3)]
private def c1 : List Atom := [Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1)]
private def c2 : List Atom := [Atom.letter (-8),Atom.letter (-7),Atom.letter (-6),Atom.letter (-5),Atom.letter (4),Atom.letter (5),Atom.letter (6),Atom.letter (7),Atom.letter (8),Atom.power c0 1 17,Atom.letter (1),Atom.letter (2),Atom.letter (3),Atom.letter (-4),Atom.letter (-3),Atom.letter (-2),Atom.letter (-1),Atom.power c1 1 17]
private def c3 : List Atom := [Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1)]
private def c4 : List Atom := [Atom.letter (-8),Atom.letter (-7),Atom.letter (-6),Atom.letter (-5),Atom.letter (4),Atom.letter (5),Atom.letter (6),Atom.letter (7),Atom.letter (8),Atom.power c0 1 5,Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (2),Atom.letter (3),Atom.letter (-2),Atom.letter (-3),Atom.letter (1),Atom.letter (2),Atom.letter (3),Atom.letter (-4),Atom.letter (-3),Atom.power c3 1 5,Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1),Atom.letter (2),Atom.letter (1),Atom.letter (-2),Atom.letter (-1)]
private def c5 : Script := Script.skip 4 (Script.done)
private def c6 : Script := Script.skip 6 (Script.done)
private def c7 : Script := Script.skip 9 (Script.diff c5 (Script.skip 53 (Script.shift 2 c3 c6 (Script.diff c5 (Script.skip 50 (Script.done))))))
def Neg8Route0Source : List Atom := c2
def Neg8Route0Path : List Atom := c4
theorem Neg8Route0 (u : Nat) : word u Neg8Route0Source = word u Neg8Route0Path :=
  run_sound c7 Neg8Route0Source Neg8Route0Path (by decide +kernel) u
#print axioms Neg8Route0
end AK3.LabelReplay
