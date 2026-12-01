import AK3FactorBridgeRead
import AK3FactorBridgeInputReduced

namespace AK3.FactorBridge.PSLSeven
open AK3.FactorWitness
open AK3.LabelReplay AK3.LabelReplay.Grounding
open AK3.LabelReplay.Grounding.Schreier AK3.LabelReplay.Grounding.Schreier.Integer

set_option maxRecDepth 16000
set_option maxHeartbeats 0

abbrev P := Equiv.Perm (Fin 8)
private def p0 : P := 1
private def p1 : P := Equiv.swap 0 1 * Equiv.swap 0 7 * Equiv.swap 0 6 * Equiv.swap 2 4 * Equiv.swap 2 3 * Equiv.swap 2 5
private def p2 : P := Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 2 5
private def p3 : P := Equiv.swap 0 1 * Equiv.swap 0 7 * Equiv.swap 2 6 * Equiv.swap 2 4
private def p4 : P := Equiv.swap 0 4 * Equiv.swap 0 6 * Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 7
private def p5 : P := Equiv.swap 1 4 * Equiv.swap 1 6 * Equiv.swap 2 7 * Equiv.swap 2 3
private def p6 : P := Equiv.swap 0 7 * Equiv.swap 0 6 * Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 1 4 * Equiv.swap 1 5
private def p7 : P := Equiv.swap 1 2 * Equiv.swap 1 5 * Equiv.swap 4 6 * Equiv.swap 4 7
private def p8 : P := Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 7 * Equiv.swap 3 6
private def p9 : P := Equiv.swap 0 5 * Equiv.swap 0 7 * Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 1 3 * Equiv.swap 1 6
private def p10 : P := Equiv.swap 0 6 * Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 1 4
private def p11 : P := Equiv.swap 0 4 * Equiv.swap 0 7 * Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 1 5 * Equiv.swap 1 6
private def p12 : P := Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 1 5 * Equiv.swap 1 6
private def p13 : P := Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 1 6 * Equiv.swap 1 7
private def p14 : P := Equiv.swap 0 1 * Equiv.swap 0 4 * Equiv.swap 0 7 * Equiv.swap 0 6 * Equiv.swap 0 2 * Equiv.swap 0 3
def tau : P := p14
def tab : Array (Array P) := #[
  #[p0, p1, p0, p0, p2, p0, p3, p0],
  #[p1, p0, p0, p2, p0, p3, p0, p0],
  #[p0, p0, p2, p0, p3, p0, p0, p4],
  #[p0, p2, p0, p3, p0, p0, p4, p0],
  #[p2, p0, p3, p0, p0, p4, p0, p5],
  #[p0, p3, p0, p0, p4, p0, p5, p0],
  #[p3, p0, p0, p4, p0, p5, p0, p0],
  #[p0, p0, p4, p0, p5, p0, p0, p6],
  #[p0, p4, p0, p5, p0, p0, p6, p0],
  #[p4, p0, p5, p0, p0, p6, p0, p7],
  #[p0, p5, p0, p0, p6, p0, p7, p0],
  #[p5, p0, p0, p6, p0, p7, p0, p0],
  #[p0, p0, p6, p0, p7, p0, p0, p8],
  #[p0, p6, p0, p7, p0, p0, p8, p0],
  #[p6, p0, p7, p0, p0, p8, p0, p9],
  #[p0, p7, p0, p0, p8, p0, p9, p0],
  #[p7, p0, p0, p8, p0, p9, p0, p0],
  #[p0, p0, p8, p0, p9, p0, p0, p10],
  #[p0, p8, p0, p9, p0, p0, p10, p0],
  #[p8, p0, p9, p0, p0, p10, p0, p11],
  #[p0, p9, p0, p0, p10, p0, p11, p0],
  #[p9, p0, p0, p10, p0, p11, p0, p0],
  #[p0, p0, p10, p0, p11, p0, p0, p12],
  #[p0, p10, p0, p11, p0, p0, p12, p0],
  #[p10, p0, p11, p0, p0, p12, p0, p13]
]
def row (i : Nat) (g : Fin 8) : P :=
  ((tab[i]?.getD #[])[g.val]?.getD 1)
def read (i : Nat) (w : List Int) : P := readW (groupOps P) (row i) w

theorem shift_row (i : Fin 24) (k : Fin 8) :
    realShift (groupOps P) (row i.val) k = row (i.val+1) k := by
  fin_cases i <;> fin_cases k <;> decide +kernel

theorem shift_last (k : Fin 8) :
    realShift (groupOps P) (row 24) k = tau * row 0 k * tau⁻¹ := by
  fin_cases k <;> decide +kernel

theorem row_uniform (i : Fin 25) :
    read i.val mWord = 1 ∧ read i.val nWord = 1 := by
  fin_cases i <;> decide +kernel

theorem row_split (i : Fin 25) :
    row i.val 1 = 1 ∨ (row i.val 0 = 1 ∧ row i.val 5 = 1) := by
  fin_cases i <;> decide +kernel

theorem row_pow (i : Fin 25) : row i.val 1 ^ (12 : Nat) = 1 := by
  fin_cases i <;> decide +kernel

def prod (f : Nat → P) : Nat → P
  | 0 => 1
  | n+1 => prod f n * f n

def vWord : List Int := [6,6,1,-6,-1,-6,1,1,1,-6,1,-6]
def H (i u : Nat) : P := row i 1 ^ u * read i vWord
def L (u : Nat) : P :=
  prod (fun i => (H i u * read i tWord * (H i u)⁻¹)⁻¹ * read i rWord) 25 * tau
def Q : P := prod (fun i => read i rWord) 25 * tau

theorem q_sq : Q ^ (2 : Nat) = 1 := by decide +kernel
theorem l4_sq : L 4 ^ (2 : Nat) ≠ 1 := by decide +kernel
theorem l10_sq : L 10 ^ (2 : Nat) ≠ 1 := by decide +kernel

#print axioms shift_row
#print axioms shift_last
#print axioms row_uniform
#print axioms row_split
#print axioms row_pow
#print axioms q_sq
#print axioms l4_sq
#print axioms l10_sq
end AK3.FactorBridge.PSLSeven

