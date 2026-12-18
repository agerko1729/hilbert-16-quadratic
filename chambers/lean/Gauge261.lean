import Sector261
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Signs
open Chambers.Affine
variable {f : Coeff} {ι : Type}

def root (f : Coeff) (v : Plane) := v ≠ 0 ∧ ang f v = 0
theorem scale_w (u v : Plane) (a b : ℝ) :
    wedge (a • u) (b • v) = a*b*wedge u v := by simp [wedge]; ring

def lists (f : Coeff) (V : ι → Plane) :=
  (∀ i, root f (V i)) ∧ ∀ i j, i ≠ j → wedge (V i) (V j) ≠ 0

theorem listed (f : Coeff) : lists f (fun i : dirs f => Limit.rep i) := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨by cases i <;> simp [Limit.rep],hi⟩
  rintro ⟨i,hi⟩ ⟨j,hj⟩ hn
  have hh : i≠j := fun he => hn (Subtype.ext he)
  cases i <;> cases j <;> simp_all [Limit.rep,wedge,sub_ne_zero]

theorem covers [Finite ι] {V : ι → Plane} (h : lists f V)
    (hc : (dirs f).encard = ENat.card ι) {p : Plane} (hp : root f p) :
    ∃ (i : ι) (t : ℝ), t ≠ 0 ∧ p = t • V i := by
  choose z c hn he using fun i => Limit.has_rep (V i) (h.1 i).1
  have hz : range z ⊆ dirs f := by
    rintro _ ⟨i,rfl⟩
    have hh := (h.1 i).2
    rw [he i,Sector.scale_a] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (hn i))
  have hi : Injective z := by
    intro i j hh
    by_contra hg
    have ht := h.2 i j hg
    rw [he i,he j,hh,scale_w] at ht
    apply ht
    unfold wedge; ring
  have hd : range z = dirs f :=
    (finite_range z).eq_of_subset_of_encard_le hz (by rw [hi.encard_range,hc])
  obtain ⟨u,t,ht,hu⟩ := Limit.has_rep p hp.1
  have hx := hp.2
  rw [hu,Sector.scale_a] at hx
  have hv : u ∈ dirs f := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ ht)
  rw [←hd] at hv
  obtain ⟨i,rfl⟩ := hv
  exact ⟨i,t/c i,div_ne_zero ht (hn i),by rw [hu,he,smul_smul,div_mul_cancel₀ _ (hn i)]⟩

theorem continuation [Finite ι] {V : ι → Plane} (hi : ¬badInfinity f)
    (h : lists f V) (hc : (dirs f).encard = ENat.card ι) :
    ∃ r : ι → Coeff → Plane, (∀ i, r i f = V i) ∧ (∀ i, ContinuousAt (r i) f) ∧
      ∀ᶠ g in 𝓝 f, lists g (fun i => r i g) ∧ (dirs g).encard = ENat.card ι := by
  have ht (i : ι) : turn f (V i) ≠ 0 := fun he => hi ⟨_,(h.1 i).1,(h.1 i).2,.inr he⟩
  choose r hr hs he using fun i => root_branch' (ht i) (h.1 i).1 (h.1 i).2
  have hp (i j : ι) : ∀ᶠ g in 𝓝 f, i ≠ j → wedge (r i g) (r j g) ≠ 0 := by
    rcases eq_or_ne i j with h'|h'
    · exact .of_forall (fun _ hu => (hu h').elim)
    have h₁ := hs i
    have h₂ := hs j
    have hu : ContinuousAt (fun g => wedge (r i g) (r j g)) f := by unfold wedge; fun_prop
    filter_upwards [hu.eventually_ne (y:=0) (by simpa [hr] using h.2 i j h')] with g hg _
    exact hg
  refine ⟨r,hr,hs,?_⟩
  have ha := ((infinity_regular_iff _).mp hi).2
  filter_upwards [eventually_all.mpr he,eventually_all.mpr (fun i => eventually_all.mpr (hp i)),
    continuous_delta.continuousAt.eventually_ne ha,Hopf.angular_persists hi] with g h₁ h₂ h₃ h₄
  exact ⟨⟨h₁,h₂⟩,by rw [count_dirs h₃,h₄,←count_dirs ha,hc]⟩

end Chambers.Signs
