import BinestSimul261
import BinestOne261

/-! Fibres over the cubic parameter in the double weak
locus deform to a common semialgebraic section. -/
open Set
noncomputable section
namespace Chambers.Binest.Simul
open Data
variable {q a r s u v t : ℝ}

theorem journey (Q A X Y : ℝ → ℝ)
    (hQ : ∀ t ∈ unitInterval, ContinuousAt Q t) (hA : ∀ t ∈ unitInterval, ContinuousAt A t)
    (hX : ∀ t ∈ unitInterval, ContinuousAt X t) (hY : ∀ t ∈ unitInterval, ContinuousAt Y t)
    (h : ∀ t ∈ unitInterval, Good (Q t) (A t) (X t) (Y t)) :
    JoinedIn twin (pair (Q 0) (A 0) (X 0) (Y 0)) (pair (Q 1) (A 1) (X 1) (Y 1)) := by
  let L := fun t => make (Q t) (A t) (X t) (Y t)
  have hc : ContinuousOn L unitInterval := by
    intro t ht
    have hh := hQ t ht
    have ha := hA t ht
    have hx := hX t ht
    have hy := hY t ht
    have hd := (h t ht).d.ne'
    apply ContinuousAt.continuousWithinAt
    have hb : ContinuousAt (fun t => B (Q t) (A t) (X t) (Y t)) t := by
      unfold B den;unfold den at hd;fun_prop (disch := assumption)
    exact cont_mk_at hh ha (ha.mul hx) hb (hb.mul hy)
  apply JoinedIn.ofLine (hc.prodMk (continuous_right.comp_continuousOn hc)) rfl rfl
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨⟨(h t ht).join,rfl⟩,(h t ht).equal⟩

def mix (a b t : ℝ) := (1-t)*a+t*b
theorem start (a b : ℝ) : mix a b 0=a := by simp [mix]
theorem finish (a b : ℝ) : mix a b 1=b := by simp [mix]
theorem blending (a b : ℝ) : Continuous (mix a b) := by unfold mix;fun_prop
theorem below (hu : r < a) (hv : s < a) (ht : t ∈ unitInterval) : mix r s t < a := by
  unfold mix;linarith only [mix_pos (sub_pos.mpr hu) (sub_pos.mpr hv) ht]
theorem above (hu : a < r) (hv : a < s) (ht : t ∈ unitInterval) : a < mix r s t := by
  unfold mix;linarith only [mix_pos (sub_pos.mpr hu) (sub_pos.mpr hv) ht]
theorem higher (h : r ≤ s) (ht : t ∈ unitInterval) : r ≤ mix r s t := by
  unfold mix;linarith only [mul_nonneg ht.1 (sub_nonneg.mpr h)]
theorem same_q (h : Good q a r s) (hu : ∀ t ∈ unitInterval, options q (mix r u t) (mix s v t)) :
    JoinedIn twin (pair q a r s) (pair q 1 u v) := by
  have hk := journey (fun _ => q) (mix a 1) (mix r u) (mix s v)
    (fun _ _ => continuousAt_const) (fun _ _ => (blending _ _).continuousAt)
    (fun _ _ => (blending _ _).continuousAt) (fun _ _ => (blending _ _).continuousAt)
    (fun t ht => ⟨above h.pos zero_lt_one ht,hu t ht,h.ne⟩)
  simpa only [start,finish] using hk

def high (q : ℝ) := 2+bound q
def middle (q : ℝ) := if q < 0 then high q else 1/2
def base (q : ℝ) := pair q 1 (middle q) (middle q)

theorem tall (hq : q<0) : options q (high q) (high q) := by
  have hh : 0 ≤ bound q := div_nonneg (sq_nonneg _) (factor hq).le
  right;unfold high
  exact ⟨hq,by linarith,by linarith,by nlinarith only [hh,sq_nonneg (bound q)]⟩
theorem short (hq : 0<q) (hh : q<1) : options q (1/2) (1/2) := by
  exact .inl ⟨hq,hh,by norm_num [thin],by norm_num [thin]⟩

theorem climb (h : Good q a r s) (hq : q<0) (he : r ≤ u) (hf : s ≤ u) :
    JoinedIn twin (pair q a r s) (pair q 1 u u) := by
  obtain ⟨_,hr,hs,ht⟩ := h.shape.resolve_left (fun h => hq.not_gt h.1)
  apply same_q h
  intro t h₀
  have h₁ := higher he h₀
  have h₂ := higher hf h₀
  exact .inr ⟨hq,hr.trans_le h₁,hs.trans_le h₂,
    ht.trans_le (mul_le_mul h₁ h₂ (zero_lt_one.trans hs).le ((zero_lt_one.trans hr).trans_le h₁).le)⟩

theorem Good.to_base (h : Good q a r s) : JoinedIn twin (pair q a r s) (base q) := by
  unfold base middle
  rcases h.shape with ⟨hq,hq',hr,hs⟩|⟨hq,_⟩
  · rw [ite_eq_right hq.not_gt]
    apply same_q h
    intro t ht
    have hh (u : ℝ) (hu : thin u) : thin (mix u (1/2) t) :=
      ⟨above hu.1 (by norm_num) ht,below hu.2 (by norm_num) ht⟩
    exact .inl ⟨hq,hq',hh _ hr,hh _ hs⟩
  rw [ite_eq_left hq]
  let b := max (max r s) (high q)
  have hb : high q ≤ b := le_max_right _ _
  have hd : Good q 1 (high q) (high q) := ⟨zero_lt_one,tall hq,h.ne⟩
  exact (climb h hq ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))).trans (climb hd hq hb hb).symm

end Chambers.Binest.Simul
