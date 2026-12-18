import Directions261
import Zeros261
import Lift261
import FourCycles.Radial

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Limit

def fixed (f : Coeff) : Set Space := {p | p ∈ disk ∧ compact f p = 0}

theorem ang_scale (f : Coeff) (c : ℝ) (v : Plane) : ang f (c • v) = c^3 * ang f v := by
  unfold ang hom
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem unit_root (f : Coeff) : ∃ v ∈ Metric.sphere (0:Plane) 1, ang f v = 0 := by
  obtain ⟨B,h⟩ := FourCycles.radial_frame (field f)
  rw [field_T] at h
  refine ⟨‖B.v‖⁻¹ • B.v,?_,by rw [ang_scale,h,mul_zero]⟩
  simp [norm_smul, B.nonzero]

def rep (s : Option ℝ) : Plane := s.elim (1,0) fun x => (x,1)

theorem has_rep (v : Plane) (hv : v ≠ 0) : ∃ (s : Option ℝ) (t : ℝ), t ≠ 0 ∧ v = t • rep s := by
  by_cases h : v.2 = 0
  · have h' : v.1 ≠ 0 := fun he => hv (Prod.ext he h)
    exact ⟨none,v.1,h',by ext <;> simp [rep,h]⟩
  · refine ⟨some (v.1 / v.2),v.2,h,?_⟩
    ext <;> simp [rep]; field_simp

def pair (v : Plane) : Set Space := {z | z ∈ disk ∧ ∃ t : ℝ, z = (t • v,0)}

theorem finite_pair (v : Plane) : (pair v).Finite := by
  rcases (pair v).eq_empty_or_nonempty with h|⟨a,ha,u,rfl⟩
  · simp [h]
  have key (t : ℝ) (h : (t • v,(0:ℝ)) ∈ disk) : t^2*(v.1^2 + v.2^2) = 1 := by
    have hh := h.1
    change (t*v.1)^2+(t*v.2)^2+0^2=1 at hh
    linear_combination hh
  apply (finite_singleton ((-u) • v,(0:ℝ)) |>.insert (u • v,0)).subset
  rintro _ ⟨hz,t,rfl⟩
  have he := key u ha
  have he' := key t hz
  have he'' : t^2 = u^2 := by linear_combination u^2 * he' - t^2 * he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he'' with hh|hh <;> simp [hh]

theorem simple_finite_fixed {f : Coeff} (hs : SimpleZeros f) (hi : ¬badInfinity f) : (fixed f).Finite := by
  obtain ⟨hl,hd⟩ := (infinity_regular_iff f).mp hi
  have hf' := (Zeros.finite hl hs).image Lift.up
  have hd' := (finite_of_encard_eq_coe (count_dirs hd)).biUnion
    (fun s _ => finite_pair (rep s))
  refine (hf'.union hd').subset ?_
  rintro z ⟨hm,hz⟩
  rcases eq_or_lt_of_le hm.2 with h|h
  · right
    have he : z = (z.1,0) := Prod.ext rfl h.symm
    have hp : z.1.1^2 + z.1.2^2 = 1 := by simpa [← h] using hm.1
    rw [he] at hz
    obtain ⟨hn,hr⟩ := boundary_zero hp hz
    obtain ⟨s,t,ht,hh⟩ := has_rep _ hn
    rw [hh,ang_scale] at hr
    have hd'' : s ∈ dirs f := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ ht)
    exact mem_iUnion₂.mpr ⟨s,hd'',hm,t,Prod.ext hh h.symm⟩
  · exact .inl ⟨_,(finite_zero h.ne' hz).2,Lift.up_affine hm h⟩

theorem finite_fixed {f : Coeff} (hf : ¬badFinite f) (hi : ¬badInfinity f) : (fixed f).Finite := by
  exact simple_finite_fixed (fun p h he => hf ⟨p,h,Or.inl he⟩) hi

end Chambers.Limit
