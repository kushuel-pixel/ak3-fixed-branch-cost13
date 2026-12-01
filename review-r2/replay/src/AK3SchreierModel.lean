import AK3SchreierTransfer
import AK3LimitSemidirect
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace AK3.LabelReplay.Grounding.Schreier
open AK3.LabelReplay EndoLimit
noncomputable section
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private theorem index_succ (i : Nat) :
    indexed (i+1) = x * indexed i * x⁻¹ := by
  unfold indexed
  simp only
  rw [show ((i+1 : Nat) : Int) - 2 = (1 : Int) + ((i : Int)-2) by omega]
  simp only [zpow_add, zpow_one, neg_add, zpow_neg, inv_mul_cancel, mul_one]
  group

variable (pos : Bool) (u : Nat)
abbrev modelGroup := SD (phi pos u)
def t : modelGroup pos u := SemidirectProduct.inr (Multiplicative.ofAdd 1)
def baseMap : B →* modelGroup pos u := SemidirectProduct.inl.comp (atStage (phi pos u) 0)
def H : Ambient →* modelGroup pos u :=
    FreeGroup.lift (fun flag : Bool => if flag then baseMap pos u (gen 2) * t pos u else t pos u)

theorem H_x : H pos u x = t pos u := by simp [H,x]
theorem H_y : H pos u y = baseMap pos u (gen 2) * t pos u := by simp [H,y]

theorem advance_base (b : B) :
    t pos u * baseMap pos u b * (t pos u)⁻¹ = baseMap pos u (phi pos u b) := by
  unfold t baseMap
  simp only [MonoidHom.comp_apply]
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  change SemidirectProduct.inl (((EndoLimit.shift (phi pos u)) ^ (1 : Int)) (atStage (phi pos u) 0 b)) =
    SemidirectProduct.inl (atStage (phi pos u) 0 (phi pos u b))
  rw [zpow_one,shift_at]

theorem H_indexed1 : H pos u (indexed 1) = baseMap pos u (gen 1) := by
  have b : indexed 2 = y*x⁻¹ := by simp [indexed]
  have hm : H pos u (indexed 2) = baseMap pos u (gen 2) := by
    rw [b,map_mul,map_inv,H_x,H_y,mul_inv_cancel_right]
  have hh := congrArg (H pos u) (index_succ 1)
  rw [map_mul,map_mul,map_inv,H_x,hm] at hh
  have eq := advance_base pos u (gen 1)
  rw [phi_shift pos u 1 (by decide) (by decide)] at eq
  calc
    H pos u (indexed 1) = (t pos u)⁻¹ * (t pos u * H pos u (indexed 1) * (t pos u)⁻¹) * t pos u := by group
    _ = _ := by rw [← hh,← eq]; group

theorem H_indexed (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 8) :
    H pos u (indexed i) = baseMap pos u (gen i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i=0
    · subst i; exact H_indexed1 pos u
    · rw [index_succ,map_mul,map_mul,map_inv,H_x,ih (by omega) (by omega),advance_base,
        phi_shift pos u i (by omega) (by omega)]

theorem H_indexed9 :
    H pos u (indexed 9) = baseMap pos u (lastImage gen pos u) := by
  change H pos u (indexed (8+1)) = _
  rw [index_succ,map_mul,map_mul,map_inv,H_x,H_indexed pos u 8 (by decide) (by decide),
    advance_base,phi_last]

theorem H_reads (w : List Int) (r : ∀ i ∈ w, 1 ≤ i.natAbs ∧ i.natAbs ≤ 8) :
    H pos u (readGroup indexed w) = baseMap pos u (readGroup gen w) := by
  induction w with
  | nil => simp [readGroup]
  | cons i w ih =>
    have rr := r i (by simp)
    simp only [readGroup,map_mul,ih (fun j hj => r j (List.mem_cons_of_mem _ hj)),signed]
    split <;> simp only [map_inv,H_indexed pos u _ rr.1 rr.2]

theorem kills_relator :
    H pos u (f * gj (expOf pos u) * r * (gj (expOf pos u))⁻¹) = 1 := by
  rw [mapped_relator_iff,H_indexed9,lastImage_matches]
  rw [H_reads pos u D (by decide +kernel),H_reads pos u M (by decide +kernel),
    H_reads pos u F0 (by decide +kernel),H_reads pos u N (by decide +kernel)]
  simp only [map_mul,map_zpow,map_inv]

theorem r_to_height :
    H pos u (x^3*r*(x^3)⁻¹) = heightOne (phi pos u) (denote gen u edgeR) := by
  rw [show x^3*r*(x^3)⁻¹ = (x^3*r*(x^4)⁻¹)*x by group, map_mul, fixedR,H_x]
  change H pos u (readGroup indexed [-6,-5,-4,-3,-2,1,2,3,4,5]) * t pos u = _
  rw [H_reads pos u _ (by decide +kernel)]
  rfl

theorem e_to_height :
    H pos u (x^3*e*(x^3)⁻¹) = heightOne (phi pos u) (denote gen u edgeE) := by
  rw [show x^3*e*(x^3)⁻¹ = (x^3*e*(x^4)⁻¹)*x by group, map_mul, fixedE,H_x]
  change H pos u (readGroup indexed [-6,5]) * t pos u = _
  rw [H_reads pos u _ (by decide +kernel)]
  rfl

theorem model_no_conjugator
    (none : ∀ h : B, h ≠ denote gen u edgeE * phi pos u h * (denote gen u edgeR)⁻¹)
    (k : modelGroup pos u) :
    k * H pos u r ≠ H pos u e * k := by
  intro he
  let a := H pos u (x^3)
  have R' : heightOne (phi pos u) (denote gen u edgeR) = a * H pos u r * a⁻¹ := by
    rw [← r_to_height pos u]; simp [a,map_mul,map_inv]
  have E' : heightOne (phi pos u) (denote gen u edgeE) = a * H pos u e * a⁻¹ := by
    rw [← e_to_height pos u]; simp [a,map_mul,map_inv]
  have hh : (a*k*a⁻¹) * heightOne (phi pos u) (denote gen u edgeR) =
      heightOne (phi pos u) (denote gen u edgeE) * (a*k*a⁻¹) := by
    rw [R',E']
    calc
      _ = a*(k * H pos u r)*a⁻¹ := by group
      _ = _ := by rw [he]; group
  obtain ⟨z,eq⟩ := conjugator_gives_base (phi pos u) (denote gen u edgeE)
    (denote gen u edgeR) (a*k*a⁻¹) hh
  exact none z eq

def relWord (j : Int) : Ambient := f * gj j * r * (gj j)⁻¹
def relNormal (j : Int) : Subgroup Ambient := Subgroup.normalClosure ({relWord j} : Set Ambient)
instance relNormal_normal (j : Int) : (relNormal j).Normal := by
  unfold relNormal
  infer_instance
abbrev RelQuot (j : Int) := Ambient ⧸ relNormal j

theorem relNormal_ker : relNormal (expOf pos u) ≤ (H pos u).ker := by
  unfold relNormal
  apply Subgroup.normalClosure_le_normal
  intro g gmem
  have gl : g = relWord (expOf pos u) := gmem
  rw [gl]
  exact MonoidHom.mem_ker.mpr (kills_relator pos u)

def quotientModel : RelQuot (expOf pos u) →* modelGroup pos u :=
  QuotientGroup.lift _ (H pos u) (relNormal_ker pos u)

theorem quotient_no_conjugator
    (none : ∀ h : B, h ≠ denote gen u edgeE * phi pos u h * (denote gen u edgeR)⁻¹)
    (k : RelQuot (expOf pos u)) :
    k * (r : RelQuot (expOf pos u)) ≠ (e : RelQuot (expOf pos u)) * k := by
  intro eq
  have hh := congrArg (quotientModel pos u) eq
  simp only [quotientModel,map_mul,QuotientGroup.lift_mk] at hh
  exact model_no_conjugator pos u none (quotientModel pos u k) hh

#print axioms quotient_no_conjugator
#print axioms kills_relator
#print axioms r_to_height
#print axioms e_to_height
end
end AK3.LabelReplay.Grounding.Schreier
