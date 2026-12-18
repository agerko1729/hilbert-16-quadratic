import TwinFrame261
import TwinRaise261

/-! Deformation to a common section of the nodal region. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin
open Chambers.Affine Wheel
variable {f : Coeff} {i k e t : ℝ}

theorem interval {F : ℝ → Coeff} (h : Continuous F) (he : e ≤ t)
    (hu : ∀ x ∈ Icc e t, F x ∈ U) : JoinedIn U (F e) (F t) := by
  let G := fun s : ℝ => F (e+(t-e)*s)
  have hc : Continuous G := by unfold G; fun_prop
  refine JoinedIn.ofLine hc.continuousOn (by simp [G]) (by simp [G]) ?_
  rintro _ ⟨s,hs,rfl⟩
  apply hu
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr he) hs.1]
  linarith only [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr he)]

namespace Pair
variable (a : Pair)

def height := 1 + |a.β| + 4*a.g*a.v
def top := a.form a.height

theorem high (h : a.Good) (he : a.height ≤ e) : |a.β| < e := by
  unfold height at he
  linarith only [he,mul_pos h.1 h.2.1]

theorem nodal (h : a.Good) (hc : 0 < a.cross) (he : a.height ≤ e) : Nonfocal (a.form e) := by
  rintro ⟨x,y⟩ hp
  by_cases hy : y = 0
  · subst y
    have hx : x^2 = 1 := a.axis h hp rfl
    have ht := a.source (a.high h he) hx
    have hgv := mul_pos h.1 h.2.1
    have hd := mul_pos hgv (a.width (i:=-x) h (by simpa using hx))
    have ht' : 1+4*(a.g*a.v) ≤ tr (a.form e) (x,0) := by
      unfold height at he
      rw [a.rate]
      rcases sq_eq_one_iff.mp hx with h₁|h₁ <;> rw [h₁] <;>
        linarith only [he,le_abs_self a.β,neg_le_abs a.β]
    have he' : det (a.form e) (x,0) < 4*(a.g*a.v) := by
      rw [a.index]
      linarith only [hd,congrArg (fun t : ℝ => a.g*a.v*t) hx]
    nlinarith only [ht',he',ht,hgv,sq_nonneg (1-4*(a.g*a.v))]
  linarith only [a.saddle h hc hp hy,sq_nonneg (tr (a.form e) (x,y))]

def Ready := a.Good ∧ 0 < a.cross ∧ delta (a.form 0) ≠ 0

theorem mem (h : a.Ready) (he : a.height ≤ e) : a.form e ∈ U := by
  have hz := a.finite h.1 (a.high h.1 he) h.2.1
  refine (a.nodal h.1 h.2.1 he).regular ?_ (fun p hp hd => hz ⟨p,hp,.inl hd⟩)
  exact infinity_regular (a.vacant_degree h.1 h.2.1 _).2 ((a.delta_eq 0 e).trans_ne h.2.2)

theorem ascend (h : a.Ready) (hm : a.μ ≠ 0) (he : |a.β| < e)
    (hu : a.form e ∈ U) (ho : NoOrbit (a.form e)) : JoinedIn U (a.form e) a.top := by
  rcases le_total e a.height with ha|ha
  · exact interval a.cont ha (fun t ht => a.raise h.1 hm he h.2.1 hu ho ht.1)
  exact (interval a.cont ha (fun t ht => a.mem h ht.1)).symm

theorem perturb (h : a.Good) (he : |a.β| < e) (hu : a.form e ∈ U) :
    ∃ b : Pair, b.Good ∧ b.μ ≠ 0 ∧ |b.β| < e ∧ JoinedIn U (a.form e) (b.form e) := by
  by_cases hm : a.μ ≠ 0
  · exact ⟨a,h,hm,he,JoinedIn.refl hu⟩
  let b := fun t : ℝ => { a with μ := t }
  have he' : b 0 = a := by unfold b; rw [←not_ne_iff.mp hm]
  let F := fun t => (b t).form e
  have h0 : F 0 = a.form e := by unfold F; rw [he']
  have hc : Continuous F := by
    apply continuous_pi; intro i; fin_cases i <;> simp [F,b,form] <;> fun_prop
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((open_U.preimage hc).mem_nhds (show F 0 ∈ U by rwa [h0]))
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  refine ⟨b t,h,ht.ne',he,?_⟩
  rw [←h0]
  exact interval hc ht.le (fun _ hu => hs ⟨hl.trans_le hu.1,hu.2.trans_lt ht'⟩)

theorem mid (h : a.Ready) :
    ∃ b : Pair, b.Ready ∧ b.ρ = 0 ∧ JoinedIn U a.top b.top := by
  let b := fun t : ℝ => { a with ρ := t*a.ρ }
  have he : b 1 = a := by simp [b]
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : (b t).Ready := by
    have hρ : (t*a.ρ)^2 < 1 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ht.1,ht.2])).trans_lt h.1.2.2
    refine ⟨⟨h.1.1,h.1.2.1,hρ⟩,h.2.1,?_⟩
    exact h.2.2
  let F := fun t : ℝ => (b t).top
  have hc : Continuous F := by
    apply continuous_pi; intro i; fin_cases i <;> simp [top,height,F,b,form] <;> fun_prop
  have hj := interval hc zero_le_one (fun t ht => (b t).mem (hh t ht) le_rfl)
  exact ⟨b 0,hh 0 (by simp),by simp [b],by simpa only [F,he] using hj.symm⟩

end Pair

theorem reach (hf : f ∈ U) (ho : NoOrbit f) (hs : 2 ≤ (Zeros.sources f).ncard)
    (hl : leadingTag f = 0) :
    ∃ b : Pair, b.Ready ∧ b.ρ = 0 ∧ JoinedIn U f b.top := by
  obtain ⟨a,e,ha,he,hj⟩ := normalize hf hs
  obtain ⟨b,hb,hm,he,hk⟩ := a.perturb ha he hj.target_mem
  have hu := hk.target_mem
  have hh := mk_eq_of_joined (hj.trans hk).joined_subtype
  have he' : b.Ready := ⟨hb,b.good_degree hb (regular_of_mem hu) ((tags_eq hh).2.symm.trans hl),
    (b.delta_eq e 0).trans_ne (delta_ne_zero hu)⟩
  have hd := b.ascend he' hm he hu ((noOrbit_eq hh).mp ho)
  obtain ⟨c,hc,hρ,hh⟩ := b.mid he'
  exact ⟨c,hc,hρ,((hj.trans hk).trans hd).trans hh⟩

end Chambers.Twin
