import AK3SchreierModel
namespace AK3.LabelReplay.Grounding.Schreier.Integer
open AK3.LabelReplay EndoLimit
noncomputable section
set_option maxRecDepth 16000

def lastImageZ (j : Int) : B :=
  readGroup gen D * ((readGroup gen M)^j)⁻¹ * readGroup gen F0 * (readGroup gen N)^j

def phiZ (j : Int) : B →* B :=
  FreeGroup.lift (fun i : Fin 8 => if i.val=7 then lastImageZ j else gen (i.val+2))

theorem phiZ_shift (j : Int) (i : Nat) (h₁ : 1 ≤ i) (h₂ : i < 8) :
    phiZ j (gen i) = gen (i+1) := by
  have h : (i-1)%8 = i-1 := Nat.mod_eq_of_lt (by omega)
  have m : (i-1)+1=i := by omega
  have k : i-1 ≠ 7 := by omega
  simp [gen,phiZ,h,m,k]
theorem phiZ_last (j : Int) : phiZ j (gen 8) = lastImageZ j := by
  simp [gen,phiZ]

private theorem index_succ (i : Nat) :
    indexed (i+1) = x * indexed i * x⁻¹ := by
  unfold indexed
  simp only
  rw [show ((i+1 : Nat) : Int) - 2 = (1 : Int) + ((i : Int)-2) by omega]
  simp only [zpow_add, zpow_one, neg_add, zpow_neg]
  group

variable (j : Int)
abbrev modelGroup := SD (phiZ j)
def t : modelGroup j := SemidirectProduct.inr (Multiplicative.ofAdd 1)
def baseMap : B →* modelGroup j := SemidirectProduct.inl.comp (atStage (phiZ j) 0)
def H : Ambient →* modelGroup j :=
    FreeGroup.lift (fun flag : Bool => if flag then baseMap j (gen 2) * t j else t j)

theorem H_x : H j x = t j := by simp [H,x]
theorem H_y : H j y = baseMap j (gen 2) * t j := by simp [H,y]

theorem advance_base (b : B) :
    t j * baseMap j b * (t j)⁻¹ = baseMap j (phiZ j b) := by
  unfold t baseMap
  simp only [MonoidHom.comp_apply]
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  change SemidirectProduct.inl (((EndoLimit.shift (phiZ j)) ^ (1 : Int)) (atStage (phiZ j) 0 b)) =
    SemidirectProduct.inl (atStage (phiZ j) 0 (phiZ j b))
  rw [zpow_one,shift_at]

theorem H_indexed1 : H j (indexed 1) = baseMap j (gen 1) := by
  have b : indexed 2 = y*x⁻¹ := by simp [indexed]
  have hm : H j (indexed 2) = baseMap j (gen 2) := by
    rw [b,map_mul,map_inv,H_x,H_y,mul_inv_cancel_right]
  have hh := congrArg (H j) (index_succ 1)
  rw [map_mul,map_mul,map_inv,H_x,hm] at hh
  have eq := advance_base j (gen 1)
  rw [phiZ_shift j 1 (by decide) (by decide)] at eq
  calc
    H j (indexed 1) = (t j)⁻¹ * (t j * H j (indexed 1) * (t j)⁻¹) * t j := by group
    _ = _ := by rw [← hh,← eq]; group

theorem H_indexed (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 8) :
    H j (indexed i) = baseMap j (gen i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i=0
    · subst i; exact H_indexed1 j
    · rw [index_succ,map_mul,map_mul,map_inv,H_x,ih (by omega) (by omega),advance_base,
        phiZ_shift j i (by omega) (by omega)]

theorem H_indexed9 :
    H j (indexed 9) = baseMap j (lastImageZ j) := by
  change H j (indexed (8+1)) = _
  rw [index_succ,map_mul,map_mul,map_inv,H_x,H_indexed j 8 (by decide) (by decide),
    advance_base,phiZ_last]

theorem H_reads (w : List Int) (r : ∀ i ∈ w, 1 ≤ i.natAbs ∧ i.natAbs ≤ 8) :
    H j (readGroup indexed w) = baseMap j (readGroup gen w) := by
  induction w with
  | nil => simp [readGroup]
  | cons i w ih =>
    have rr := r i (by simp)
    simp only [readGroup,map_mul,ih (fun j hj => r j (List.mem_cons_of_mem _ hj)),signed]
    split <;> simp only [map_inv,H_indexed j _ rr.1 rr.2]

theorem kills_relator :
    H j (f * gj j * r * (gj j)⁻¹) = 1 := by
  rw [mapped_relator_iff,H_indexed9,lastImageZ]
  rw [H_reads j D (by decide +kernel),H_reads j M (by decide +kernel),
    H_reads j F0 (by decide +kernel),H_reads j N (by decide +kernel)]
  simp only [map_mul,map_zpow,map_inv]

theorem r_to_height :
    H j (x^3*r*(x^3)⁻¹) = heightOne (phiZ j) (denote gen u edgeR) := by
  rw [show x^3*r*(x^3)⁻¹ = (x^3*r*(x^4)⁻¹)*x by group, map_mul, fixedR,H_x]
  change H j (readGroup indexed [-6,-5,-4,-3,-2,1,2,3,4,5]) * t j = _
  rw [H_reads j _ (by decide +kernel)]
  rfl

theorem e_to_height :
    H j (x^3*e*(x^3)⁻¹) = heightOne (phiZ j) (denote gen u edgeE) := by
  rw [show x^3*e*(x^3)⁻¹ = (x^3*e*(x^4)⁻¹)*x by group, map_mul, fixedE,H_x]
  change H j (readGroup indexed [-6,5]) * t j = _
  rw [H_reads j _ (by decide +kernel)]
  rfl

theorem model_no_conjugator
    (none : ∀ h : B, h ≠ denote gen u edgeE * phiZ j h * (denote gen u edgeR)⁻¹)
    (k : modelGroup j) :
    k * H j r ≠ H j e * k := by
  intro he
  let a := H j (x^3)
  have R' : heightOne (phiZ j) (denote gen u edgeR) = a * H j r * a⁻¹ := by
    rw [← r_to_height j]; simp [a,map_mul,map_inv]
  have E' : heightOne (phiZ j) (denote gen u edgeE) = a * H j e * a⁻¹ := by
    rw [← e_to_height j]; simp [a,map_mul,map_inv]
  have hh : (a*k*a⁻¹) * heightOne (phiZ j) (denote gen u edgeR) =
      heightOne (phiZ j) (denote gen u edgeE) * (a*k*a⁻¹) := by
    rw [R',E']
    calc
      _ = a*(k * H j r)*a⁻¹ := by group
      _ = _ := by rw [he]; group
  obtain ⟨z,eq⟩ := conjugator_gives_base (phiZ j) (denote gen u edgeE)
    (denote gen u edgeR) (a*k*a⁻¹) hh
  exact none z eq

theorem relNormal_ker : relNormal j ≤ (H j).ker := by
  unfold relNormal
  apply Subgroup.normalClosure_le_normal
  intro g gmem
  have gl : g = relWord j := gmem
  rw [gl]
  exact MonoidHom.mem_ker.mpr (kills_relator j)

def quotientModel : RelQuot j →* modelGroup j :=
  QuotientGroup.lift _ (H j) (relNormal_ker j)

theorem quotient_no_conjugator
    (none : ∀ h : B, h ≠ denote gen u edgeE * phiZ j h * (denote gen u edgeR)⁻¹)
    (k : RelQuot j) :
    k * (r : RelQuot j) ≠ (e : RelQuot j) * k := by
  intro eq
  have hh := congrArg (quotientModel j) eq
  simp only [quotientModel,map_mul,QuotientGroup.lift_mk] at hh
  exact model_no_conjugator j none (quotientModel j k) hh

#print axioms quotient_no_conjugator
#print axioms kills_relator
#print axioms r_to_height
#print axioms e_to_height
end
end AK3.LabelReplay.Grounding.Schreier.Integer
