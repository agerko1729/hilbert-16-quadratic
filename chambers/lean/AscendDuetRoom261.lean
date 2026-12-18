import AscendDuetLong261

/-! Every occupied mark of nonnegative first order in
    the weak dual band lies strictly before the turning ordinate. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
variable {p : Params} {b : FourCycles.Positive.Profile} {m : Plane}
  (w : Banks p b m) (h : Focused p) (hu : 0≤score p)

include w h hu in
theorem grade_lower : p.k<p.q*p.A ∧ p.k*(1+p.A)^2≤(p.q*p.A-p.k)*(b.S-1) := by
  have hv := (initial w.band h w.cold.repr hu).1
  rw [score_formula h w.cold.repr] at hu
  have ht := nonneg_of_mul_nonneg_right hu b.u_pos
  refine ⟨hv,?_⟩
  unfold Params.k at ht ⊢
  linarith only [ht]

include w h in
theorem S_bound : B p*b.S<2 := by
  have ht := w.band.cap w.cold.repr
  rw [root_radius h w.cold.repr] at ht
  have hi := (bounds w.region).2.2.2.1
  apply lt_of_mul_lt_mul_left _ w.region.pos.le
  linarith only [ht,mul_lt_mul_of_pos_left hi w.region.pos]

include w h hu in
theorem grade_high : 2/3<p.q := by
  obtain ⟨hz,hg⟩ := grade_lower w h hu
  have hS : b.S<4 := by
    have he := (bounds w.region).1
    linarith only [S_bound w h,mul_lt_mul_of_pos_right he b.S_pos]
  have hk := left_k w.region
  have ha := w.region.pos
  have hq := w.region.left
  have hs := mul_lt_mul_of_pos_left hS (sub_pos.mpr hz)
  by_contra! hn
  have h₁ : 1/3≤p.k := by unfold Params.k;linarith only [hn]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1+p.A))
  have h₃ := mul_le_mul_of_nonneg_right hn ha.le
  linarith only [hg,h₁,h₂,h₃,hs,sq_nonneg (p.A-2)]

include w h hu in
theorem grade_room (hc : Carry p) : 0<Shelf.room p p.A := by
  by_contra! hn
  have hr : 1+p.q≤p.k*p.A := sub_nonpos.mp hn
  have ht := grade_high w h hu
  have hk := left_k w.region
  have hA := w.region.pos
  have hq := w.region.left
  have hs : 3≤b.S := by
    obtain ⟨hz,hg⟩ := grade_lower w h hu
    by_contra! he
    have hl := mul_lt_mul_of_pos_left he (sub_pos.mpr hz)
    have hj := mul_le_mul_of_nonneg_right hr hA.le
    unfold Params.k at hj hg hl
    linarith only [hj,hg,hl,w.region.right,mul_pos hA (sub_pos.mpr w.region.right)]
  have hb : B p≤2/3 := by
    have hv : 0<B p := by linarith only [(bounds w.region).1]
    linarith only [mul_le_mul_of_nonneg_left hs hv.le,S_bound w h]
  have ha : 3≤p.A := by
    apply le_of_mul_le_mul_left _ hk
    unfold Params.k at hr ⊢
    linarith only [hr,ht]
  exact long_forbidden w.cold h hc hs hb hr ha

end Chambers.Ascend.Duets
