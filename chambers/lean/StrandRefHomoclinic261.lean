/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberHomoclinic.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefBranchBridge261

/-!
Remove the shape and nesting hypotheses on the homoclinic trajectory.
The first rising arch, read in the plane of position and velocity,
blocks a second rise above its maximum. The same argument shows
that the loop projects strictly beyond the turns of a periodic
trajectory. Apply this in both directions of time.

The inverse on a compact interval and the sign arguments adapt
FourCycles.SaddleFlight and FourCycles.Paired from
agerko1729/hilbert-16-quadratic, commit
6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/

open Set Filter FourCycles FourCycles.Saddle
open scoped Topology
noncomputable section
namespace ChamberHomoclinic

section

section
variable {y v : ℝ → ℝ} {a b t : ℝ}

theorem higher (ha : v t=0) (hd : 0 < deriv v t) : ∀ᶠ x in 𝓝[>] t, 0 < v x := by
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd ha
  filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with x hx hh
  exact sign_eq_one_iff.mp (hh.trans (sign_pos (sub_pos.mpr hx)))

theorem lower (ha : v t=0) (hd : deriv v t < 0) : ∀ᶠ x in 𝓝[>] t, v x < 0 := by
  have he := eventually_nhdsWithin_sign_eq_of_deriv_neg hd ha
  filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with x hx hh
  exact sign_eq_neg_one_iff.mp (hh.trans (sign_neg (sub_neg.mpr hx)))

theorem after (ha : v t=0) (hd : deriv v t < 0) (hv : ∀ x, HasDerivAt y (v x) x) :
    ∃ s, t < s ∧ v s < 0 ∧ y s < y t := by
  obtain ⟨s,hs,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (lower ha hd)
  have hu : StrictAntiOn y (Icc t s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (hv x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hv x).deriv]
    exact hh (Ioo_subset_Ioc_self hx)
  exact ⟨s,hs,hh ⟨hs,le_rfl⟩,hu (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs⟩

theorem minimum (hv : ∀ x, HasDerivAt y (v x) x) (hm : ∀ x, y t ≤ y x) :
    v t=0 ∧ 0 ≤ deriv v t := by
  have he := (show IsLocalMin y t from Eventually.of_forall hm).hasDerivAt_eq_zero (hv t)
  refine ⟨he,?_⟩
  by_contra! hh
  obtain ⟨s,_,_,hs⟩ := after he hh hv
  exact hs.not_ge (hm s)

theorem limit_min (hc : Continuous y) (hl : Tendsto y atBot (𝓝 b)) (hu : Tendsto y atTop (𝓝 b))
    (ht : y t < b) : ∃ s, ∀ x, y s ≤ y x := by
  obtain ⟨L,hL⟩ := eventually_atBot.mp (hl.eventually (Ioi_mem_nhds ht))
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hu.eventually (Ioi_mem_nhds ht))
  have hh : t ∈ Icc L U := ⟨le_of_not_gt (fun h => (hL t h.le).false),
    le_of_not_gt (fun h => (hU t h.le).false)⟩
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn ⟨t,hh⟩ hc.continuousOn
  refine ⟨s,fun x => ?_⟩
  rcases lt_or_ge x L with h|h
  · exact (hm hh).trans (hL x h.le).le
  rcases le_or_gt x U with k|k
  · exact hm ⟨h,k⟩
  exact (hm hh).trans (hU x k.le).le

/-- First contact with a level approached from below. -/
theorem first_level (hc : Continuous y) {L : ℝ} (hab : a ≤ b) (ha : y a < L) (hb : L ≤ y b) :
    ∃ s ∈ Ioc a b, y s=L ∧ (∀ u ∈ Ico a s, y u < L) ∧ 0 ≤ deriv y s := by
  let F := Icc a b ∩ y ⁻¹' {L}
  have hk : IsCompact F := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le,hb⟩
  obtain ⟨s,⟨hs,hs'⟩,hm⟩ := hk.exists_isLeast ⟨t,ht,he⟩
  change y s=L at hs'
  have has : a < s := hs.1.lt_of_ne (fun h => ha.ne (h ▸ hs'))
  have h₁ (u : ℝ) (hu : u ∈ Ico a s) : y u < L := by
    by_contra! hh
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hu.1 hc.continuousOn ⟨ha.le,hh⟩
    exact (hx.2.trans_lt hu.2).not_ge (hm ⟨⟨hx.1,(hx.2.trans hu.2.le).trans hs.2⟩,hx'⟩)
  refine ⟨s,⟨has,hs.2⟩,hs',h₁,?_⟩
  by_contra! hh
  have hd := ((differentiableAt_of_deriv_ne_zero hh.ne).hasDerivAt.sub_const L).deriv
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun x => y x-L) (hd.symm ▸ hh) (sub_eq_zero.mpr hs')
  obtain ⟨x,hx,ht⟩ := ((show ∀ᶠ x in 𝓝[<] s, x ∈ Ioo a s from Ioo_mem_nhdsLT has).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_neg (sub_neg.mpr (h₁ x (Ioo_subset_Ico_self hx))), sign_pos (sub_pos.mpr hx.2)] at ht
  contradiction
end
section
variable {y Y v V : ℝ → ℝ} {a b c d : ℝ}

/-- A rising arch of the graph (y,v) is a barrier to any other
ordinate Y whose derivative V is constrained by the same
phase-plane nonintersection rule. -/
theorem crossing (hab : a < b) (hy : Continuous y) (hv : Continuous v)
    (hm : StrictMonoOn y (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 ≤ v t) (hzero : v b=0)
    (hD : ∀ t, HasDerivAt Y (V t) t) (hV : Continuous V)
    (hcd : c ≤ d) (hbot : ∀ t ∈ Icc c d, y a ≤ Y t)
    (h₀ : Y c < y b) (h₁ : V c ≤ 0) (h₂ : y b ≤ Y d) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc c d, y s=Y t ∧ v s=V t := by
  have hc : Continuous Y := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  obtain ⟨q,hq,hq',hsmall,hend⟩ := first_level hc hcd h₀ h₂
  let T := Function.invFunOn y (Icc a b)
  have ho : SurjOn y (Icc a b) (Icc (y a) (y b)) := intermediate_value_Icc hab.le hy.continuousOn
  have ht : MapsTo T (Icc (y a) (y b)) (Icc a b) := ho.mapsTo_invFunOn
  have hs : ∀ x ∈ Icc (y a) (y b), y (T x)=x := fun _ hx => ho.rightInvOn_invFunOn hx
  have he : T (y b)=b := hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr hab.le)
  have hf : ContinuousOn T (Icc (y a) (y b)) := by
    rw [continuousOn_iff_isClosed]
    intro u hu
    refine ⟨y '' (Icc a b ∩ u),((isCompact_Icc.inter_right hu).image hy).isClosed,?_⟩
    ext x
    constructor
    · exact fun hx => ⟨⟨T x,⟨ht hx.2,hx.1⟩,hs _ hx.2⟩,hx.2⟩
    rintro ⟨⟨t,ht,rfl⟩,hx⟩
    exact ⟨show T (y t) ∈ u by rw [show T (y t)=t from hm.injOn.leftInvOn_invFunOn ht.1]; exact ht.2,hx⟩
  have hqY : MapsTo Y (Icc c q) (Icc (y a) (y b)) := by
    intro t ht
    refine ⟨hbot _ ⟨ht.1,ht.2.trans hq.2⟩,?_⟩
    rcases ht.2.lt_or_eq with hn|rfl
    · exact (hsmall _ ⟨ht.1,hn⟩).le
    exact hq'.le
  let F := fun t => V t-v (T (Y t))
  have hF : ContinuousOn F (Icc c q) := hV.continuousOn.sub
    ((hv.continuousOn.comp hf ht).comp hc.continuousOn hqY)
  have hb₀ : F c ≤ 0 := sub_nonpos.mpr (h₁.trans (hpos _ (ht (hqY (left_mem_Icc.mpr hq.1.le)))))
  have hb₁ : 0 ≤ F q := by
    unfold F
    rw [hq',he,hzero,sub_zero,←(hD q).deriv]
    exact hend
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hq.1.le hF ⟨hb₀,hb₁⟩
  exact ⟨T (Y x),ht (hqY hx),x,⟨hx.1,hx.2.trans hq.2⟩,hs _ (hqY hx),(sub_eq_zero.mp hx').symm⟩

theorem increasing (hD : ∀ t, HasDerivAt y (v t) t) (hv : Continuous v)
    (hm : ∀ t, y 0 ≤ y t) (hreg : ∀ t, v t=0 → deriv v t ≠ 0)
    (hi : ∀ s t, y s=y t → v s=v t → s=t)
    (hy : ∀ t, y t < b) (he : Tendsto y atTop (𝓝 b)) (ht : 0 < a) : 0 < v a := by
  by_contra! hn
  obtain ⟨h₀,h₁⟩ := minimum hD hm
  have h₂ := h₁.lt_of_ne (hreg 0 h₀).symm
  obtain ⟨r,hr,hp⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (higher h₀ h₂)
  have h₃ : r < a := lt_of_not_ge fun h => hn.not_gt (hp ⟨ht,h⟩)
  obtain ⟨u,hu,hu',huv,huD⟩ := first_level hv.neg h₃.le (neg_neg_of_pos (hp ⟨hr,le_rfl⟩)) (neg_nonneg.mpr hn)
  have hz : v u=0 := neg_eq_zero.mp hu'
  have hneg : deriv v u < 0 := by
    have h := hreg u hz
    rw [(differentiableAt_of_deriv_ne_zero h).hasDerivAt.neg.deriv] at huD
    exact (neg_nonneg.mp huD).lt_of_ne h
  have hu₀ := hr.trans hu.1
  have hrise (t : ℝ) (ht : t ∈ Ioo 0 u) : 0 < v t := by
    rcases le_total t r with h|h
    · exact hp ⟨ht.1,h⟩
    exact neg_neg_iff_pos.mp (huv t ⟨h,ht.2⟩)
  have hcont : Continuous y := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hmono : StrictMonoOn y (Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
    rw [interior_Icc]
    exact fun t ht => (hD t).deriv.symm ▸ hrise t ht
  have hpos (t : ℝ) (ht : t ∈ Icc 0 u) : 0 ≤ v t := by
    rcases ht.1.eq_or_lt with rfl|h
    · exact h₀.ge
    rcases ht.2.lt_or_eq with h'|rfl
    · exact (hrise t ⟨h,h'⟩).le
    exact hz.ge
  obtain ⟨s,hs,hv',hy'⟩ := after hz hneg hD
  obtain ⟨t,ht,hY⟩ := ((eventually_ge_atTop s).and (he.eventually (Ioi_mem_nhds (hy u)))).exists
  obtain ⟨x,hx,z,hz',h₄,h₅⟩ := crossing hu₀ hcont hv hmono hpos hz hD hv ht
    (fun t _ => hm t) hy' hv'.le hY.le
  exact ((hx.2.trans_lt hs).trans_le hz'.1).ne (hi _ _ h₄ h₅)
end

end

section

variable {p : Params} {b t : ℝ}

structure Path (p : Params) (b : ℝ) where
  above : p.A < b
  saddle : p.R b=0
  z : ℝ → Plane
  ode : p.field.Solution z
  moves : ∃ s t, z s ≠ z t
  plus : Tendsto z atTop (𝓝 (p.xNull b,b))
  minus : Tendsto z atBot (𝓝 (p.xNull b,b))

structure Region (p : Params) (b : ℝ) : Prop where
  range : p.saddleRange
  drift : 0 < p.A*p.t
  -- At a weak focus the value at A can be zero. The minimum
  -- of a nonconstant solution cannot be a root at a turn.
  nonpos : ∀ y ∈ Ico p.A b, p.R y ≤ 0
  pos : ∀ y ∈ Ioi b, 0 < p.R y

theorem region (s : ChamberLeft.Sink p) (a : Path p b) (hs : ∀ y, p.A < y → Saddle.slope p y<0) :
    Region p b := by
  have hb := s.A.trans a.above
  have hq : 0 < 1+2*p.q := by linarith only [s.lo]
  have hd (y : ℝ) (hy : y ∈ Ioi p.A) := W_deriv_all p s.range s.ne (s.A.trans hy) hy.ne'
  have hm : StrictAntiOn (Saddle.W p) (Ioi p.A) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro y hy
    rw [(hd y hy).deriv]
    exact mul_neg_of_neg_of_pos (hs y hy) (heightD_right p (s.A.trans hy) hy)
  have hz : Saddle.W p b=0 := by simp only [Saddle.W,a.saddle,mul_zero,zero_div]
  have hv (y : ℝ) (hy : p.A < y) : p.R y = -ChamberBranches.cover p y*Saddle.W p y := by
    rw [ChamberBranches.uncover s.A hy,ChamberRight.force,show p.A+(y-p.A)=y by ring]
  refine ⟨s.range,mul_pos s.A (inv_pos.mpr hq),?_,?_⟩
  · intro y hy
    rcases hy.1.eq_or_lt with rfl|ht
    · exact s.rneg.le
    have hu := hm ht a.above hy.2
    rw [hz] at hu
    rw [hv y ht]
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (ChamberBranches.cover_p s.A ht)) hu).le
  intro y hy
  have ht := a.above.trans hy
  have hu := hm a.above ht hy
  rw [hz] at hu
  rw [hv y ht]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (ChamberBranches.cover_p s.A ht)) hu

theorem agree {x y : Plane} (hx : x.2≠0) (he : x.2=y.2) (hv : (p.field.eval x).2=(p.field.eval y).2) :
    x=y := by
  refine Prod.ext ?_ he
  rw [p.field_eval,p.field_eval,←he] at hv
  exact mul_right_cancel₀ hx (add_right_cancel hv)

namespace Path
variable (a : Path p b) (u : Region p b)

def y (t : ℝ) := (a.z t).2
def v (t : ℝ) := (p.field.eval (a.z t)).2

theorem cont : Continuous a.z := continuous_iff_continuousAt.mpr (fun t => (a.ode t).continuousAt)
theorem vc : Continuous a.v := (p.field.smooth.continuous.comp a.cont).snd
theorem yd (t : ℝ) : HasDerivAt a.y (a.v t) t := (a.ode t).snd
theorem ve (t : ℝ) : a.v t=(a.z t).1*a.y t+p.A*p.t := by rw [v,p.field_eval]; rfl

theorem vd (t : ℝ) :
    HasDerivAt a.v ((p.field.eval (a.z t)).1*a.y t+(a.z t).1*a.v t) t := by
  have hx : HasDerivAt (fun x => (a.z x).1) (p.field.eval (a.z t)).1 t := (a.ode t).fst
  exact ((hx.mul (a.yd t)).add_const (p.A*p.t)).congr_of_eventuallyEq (Eventually.of_forall a.ve)

theorem yc : Continuous a.y := a.cont.snd
theorem left : Tendsto a.y atBot (𝓝 b) := (continuous_snd.tendsto _).comp a.minus
theorem right : Tendsto a.y atTop (𝓝 b) := (continuous_snd.tendsto _).comp a.plus

theorem regular (t : ℝ) : p.field.eval (a.z t) ≠ 0 := by
  intro h
  have hc : p.field.Solution (fun _ => a.z t) := fun s => by rw [h]; exact hasDerivAt_const s _
  have he := a.ode.unique hc (a := t) rfl
  obtain ⟨s,r,hn⟩ := a.moves
  exact hn ((congrFun he s).trans (congrFun he r).symm)

include u in
theorem no_meet (L : Loop p.field) (s t : ℝ) : a.z s ≠ L.z t := by
  intro h
  have he := (a.ode.shift s).unique (L.ode.shift t) (a := 0) (by simpa using h)
  have hh (r : ℝ) : a.z r ∈ Set.range L.z := by
    refine ⟨r-s+t,?_⟩
    simpa only [sub_add_cancel] using (congrFun he (r-s)).symm
  obtain ⟨x,hx⟩ := L.compact.isClosed.mem_of_tendsto a.plus (Eventually.of_forall hh)
  apply L.regular x
  rw [hx,p.field_nullcline (u.range.1.trans a.above).ne',a.saddle]
  rfl

include u in
theorem inj : Function.Injective a.z := by
  have hd (s t : ℝ) (h : s<t) (he : a.z s=a.z t) : False := by
    have hf := (a.ode.shift (t-s)).unique a.ode (a := s) (by rw [show s+(t-s)=t by ring,he])
    let L : Loop p.field := ⟨a.z,a.ode,a.moves,t-s,sub_pos.mpr h,congrFun hf⟩
    exact a.no_meet u L s s rfl
  intro s t he
  exact le_antisymm (le_of_not_gt fun h => hd _ _ h he.symm) (le_of_not_gt fun h => hd _ _ h he)

include u in
theorem positive (t : ℝ) : 0 < a.y t := by
  obtain ⟨s,hs,hv⟩ := ((eventually_lt_atBot t).and
    (a.left.eventually (Ioi_mem_nhds (u.range.1.trans a.above)))).exists
  have h (x : ℝ) (_ : x ∈ Icc s t) (hz : -a.y x=0) : -a.v x<0 := by
    rw [a.ve,neg_eq_zero.mp hz,mul_zero,zero_add]
    exact neg_neg_of_pos u.drift
  exact neg_neg_iff_pos.mp (Barriers.fence (fun x _ => (a.yd x).neg) (neg_nonpos.mpr hv.le) h t ⟨hs,le_rfl⟩)

include u in
theorem turn (ht : a.v t=0) : a.z t=(p.xNull (a.y t),a.y t) := by
  apply agree (p := p) (y := (p.xNull (a.y t),a.y t)) (a.positive u t).ne' rfl
  rw [p.field_nullcline (a.positive u t).ne']
  exact ht

include u in
theorem turns (ht : a.v t=0) : deriv a.v t=a.y t*p.R (a.y t) ∧ p.R (a.y t) ≠ 0 := by
  have he : p.field.eval (a.z t)=(p.R (a.y t),0) :=
    (congrArg _ (a.turn u ht)).trans (p.field_nullcline (a.positive u t).ne')
  refine ⟨?_,?_⟩
  · rw [(a.vd t).deriv,ht,mul_zero,add_zero,he,mul_comm]
  intro hh
  apply a.regular t
  rw [he,hh]
  rfl
end Path
namespace Path
variable {p : Params} {b s t j : ℝ} (a : Path p b) (u : Region p b)

include u in
theorem below (t : ℝ) : a.y t < b := by
  have hne (s : ℝ) (hm : ∀ t, a.y t ≤ a.y s) : a.y s < b := by
    obtain ⟨he,hg⟩ := minimum (fun x => (a.yd x).neg) (fun x => neg_le_neg (hm x))
    have ht : a.v s=0 := neg_eq_zero.mp he
    have hd : deriv a.v s ≤ 0 := by
      change 0 ≤ deriv (-a.v) s at hg
      rw [(a.vd s).differentiableAt.hasDerivAt.neg.deriv] at hg
      exact neg_nonneg.mp hg
    obtain ⟨hv,hn⟩ := a.turns u ht
    rw [hv] at hd
    by_contra! hx
    rcases hx.eq_or_lt with hh|hh
    · exact hn ((congrArg p.R hh.symm).trans a.saddle)
    exact hd.not_gt (mul_pos (a.positive u _) (u.pos _ hh))
  have h (t : ℝ) : a.y t ≤ b := by
    by_contra! hh
    obtain ⟨s,hs⟩ := limit_min a.yc.neg a.left.neg a.right.neg (neg_lt_neg hh)
    exact hh.not_ge ((neg_le_neg_iff.mp (hs t)).trans (hne s (fun z => neg_le_neg_iff.mp (hs z))).le)
  rcases (h t).lt_or_eq with hl|he
  · exact hl
  exact hne t (fun x => (h x).trans_eq he.symm)

include u in
theorem low : ∃ s, (∀ x, a.y s ≤ a.y x) ∧ a.v s=0 ∧ a.y s < p.A := by
  obtain ⟨s,hs⟩ := limit_min a.yc a.left a.right (a.below u 0)
  obtain ⟨hv,hd⟩ := minimum a.yd hs
  refine ⟨s,hs,hv,?_⟩
  rw [(a.turns u hv).1] at hd
  by_contra! hh
  have hR := lt_of_le_of_ne (u.nonpos _ ⟨hh,a.below u s⟩) (a.turns u hv).2
  exact hd.not_gt (mul_neg_of_pos_of_neg (a.positive u _) hR)

theorem limits (s : ℝ) (hj : j^2=1) :
    Tendsto (fun t => a.z (j*t+s)) atTop (𝓝 (p.xNull b,b)) := by
  have hs : j=1 ∨ j= -1 := (sq_eq_one_iff).mp hj
  rcases hs with rfl|rfl
  · simp only [one_mul]
    exact a.plus.comp (tendsto_atTop.mpr fun x => by
      filter_upwards [eventually_ge_atTop (x-s)] with t ht
      linarith only [ht])
  simp only [neg_one_mul]
  exact a.minus.comp (tendsto_atBot.mpr fun x => by
    filter_upwards [eventually_ge_atTop (s-x)] with t ht
    linarith only [ht])

include u in
theorem advance (hs : ∀ t, a.y s ≤ a.y t) (hj : j^2=1) (ht : 0 < t) :
    0 < j*a.v (j*t+s) := by
  let T := fun x : ℝ => j*x+s
  let Y := fun x => a.y (T x)
  let V := fun x => j*a.v (T x)
  have hn : j ≠ 0 := by rintro rfl; norm_num at hj
  have hd (x : ℝ) : HasDerivAt T j x := by
    simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul j).add_const s)
  have hD (x : ℝ) : HasDerivAt Y (V x) x := ((a.yd (T x)).comp x (hd x)).congr_deriv (mul_comm _ _)
  have hV (x : ℝ) : HasDerivAt V (deriv a.v (T x)) x := by
    refine (((a.vd (T x)).differentiableAt.hasDerivAt.comp x (hd x)).const_mul j).congr_deriv ?_
    linear_combination deriv a.v (T x)*hj
  have hc : Continuous V := continuous_iff_continuousAt.mpr (fun x => (hV x).continuousAt)
  have hm (x : ℝ) : Y 0 ≤ Y x := by simpa only [Y,T,mul_zero,zero_add] using hs (j*x+s)
  have hreg (x : ℝ) (hx : V x=0) : deriv V x ≠ 0 := by
    obtain ⟨hl,hh⟩ := a.turns u ((mul_eq_zero.mp hx).resolve_left hn)
    rw [(hV x).deriv,hl]
    exact mul_ne_zero (a.positive u _).ne' hh
  have hi (x y : ℝ) (he : Y x=Y y) (hv : V x=V y) : x=y := by
    have hav : a.v (T x)=a.v (T y) := mul_left_cancel₀ hn hv
    have h := a.inj u (agree (p := p) (a.positive u (T x)).ne' he hav)
    exact mul_left_cancel₀ hn (add_right_cancel h)
  have he : Tendsto Y atTop (𝓝 b) := (continuous_snd.tendsto _).comp (a.limits s hj)
  change 0 < V t
  exact increasing hD hc hm hreg hi (fun x => a.below u _) he ht
end Path
variable {p : Params} {b s t : ℝ} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}

namespace Path
variable (a : Path p b) (u : Region p b)
include u

theorem enclose (h : ∀ t, a.y s ≤ a.y t) (hA : a.y s < p.A) {L : Loop p.field} (d : TwoArcs p L) :
    a.y s < d.lo ∧ d.hi < b := by
  have hu : d.hi < b := by
    have hd : p.R d.hi < 0 := d.top
    by_contra! hn
    rcases hn.eq_or_lt with he|hl
    · rw [←he,a.saddle] at hd
      exact hd.false
    exact hd.not_ge (u.pos _ hl).le
  refine ⟨?_,hu⟩
  by_contra! hh
  have hp : ∀ t ∈ Icc d.a d.b, 0 ≤ d.dy t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hl
    · exact d.turn_a.ge
    rcases ht.2.lt_or_eq with ht|rfl
    · exact (d.rising t ⟨hl,ht⟩).le
    exact d.turn_b.ge
  have hc : Continuous d.dy := continuous_iff_continuousAt.mpr (fun t => (d.dy_deriv t).continuousAt)
  have hv := (minimum a.yd h).1
  obtain ⟨t,ht,hy⟩ := ((eventually_ge_atTop s).and (a.right.eventually (Ioi_mem_nhds hu))).exists
  obtain ⟨x,_,y,_,h₁,h₂⟩ := crossing d.ab d.y_cont hc d.rising_mono hp d.turn_b
    a.yd a.vc ht (fun t _ => hh.trans (h t)) (hA.trans d.middle.2) hv.le hy.le
  exact a.no_meet u L y x (agree (p := p) (a.positive u y).ne' h₁.symm h₂.symm)

/-- Normalize the connection independently of any closed orbit. -/
theorem retime : ∃ (c : ChamberRight.Homoclinic p) (s : ℝ),
    p.A+c.h=b ∧ c.z=(fun t => a.z (t+s)) ∧ p.A-c.M=a.y s ∧
      (∀ x, a.y s ≤ a.y x) ∧ a.y s < p.A := by
  obtain ⟨s,hs,hv,hA⟩ := a.low u
  have hup : p.A+(b-p.A)=b := by ring
  have hlo : p.A-(p.A-a.y s)=a.y s := by ring
  let c : ChamberRight.Homoclinic p := {
    h := b-p.A, M := p.A-a.y s,top := sub_pos.mpr a.above,bottom := sub_pos.mpr hA,
    positive := sub_lt_self _ (a.positive u s),
    saddle := by rw [hup,a.saddle],
    z := fun t => a.z (t+s),ode := a.ode.shift s,
    turn := by rw [zero_add,hlo]; exact a.turn u hv,
    advance := fun _ _ hj ht => a.advance u hs hj ht,
    stop := by intro j hj; rw [hup]; exact a.limits s hj }
  exact ⟨c,s,hup,rfl,hlo,hs,hA⟩

theorem normalize (hr : ReturnAt p.field Γ P r) (hΓ : Γ ⊆ upperHalfPlane) :
    ∃ c : ChamberRight.Homoclinic p, p.A+c.h=b ∧ (∃ t : ℝ, c.z = fun s => a.z (s+t)) ∧
      ∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h) := by
  obtain ⟨c,s,hup,heq,hlo,hs,hA⟩ := a.retime u
  refine ⟨c,hup,⟨s,heq⟩,?_⟩
  obtain ⟨L,he,d,_⟩ := flights_of_return u.range hΓ hr
  obtain ⟨h₁,h₂⟩ := a.enclose u hs hA d
  intro x hx
  obtain ⟨hl,hu⟩ := ChamberBranches.bounds d (he.symm ▸ hx)
  exact ⟨hlo.trans_lt (h₁.trans_le hl),(hu.trans_lt h₂).trans_eq hup.symm⟩
end Path

theorem geometry (hp : p.admissible) (hC : 0 < p.C) (a : Path p b)
    (hr : ReturnAt p.field Γ P r) (hΓ : Γ ⊆ upperHalfPlane) :
    ∃ c : ChamberRight.Homoclinic p, p.A+c.h=b ∧ (∃ t : ℝ, c.z = fun s => a.z (s+t)) ∧
      ∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h) := by
  have s := ChamberRight.Positive.sink hp
  have u := region s a (fun _ hy => (ChamberRight.Positive.slope_bound hp hy).trans
    (mul_neg_of_neg_of_pos (neg_neg_of_pos s.kpos) hC))
  exact a.normalize u hr hΓ

theorem negative_geometry (hA : 0 < p.A) (hl : -1/2 < p.q) (hh : p.q < 0)
    (ht : 0 ≤ p.θ) (hα : 0 < p.α) (a : Path p b) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (hΓ : Γ ⊆ upperHalfPlane) :
    ∃ c : ChamberRight.Homoclinic p, p.A+c.h=b ∧ (∃ t : ℝ, c.z = fun s => a.z (s+t)) ∧
      ∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h) := by
  have hw := ChamberLoopGeometry.Negative.coefficients hA hl hh ht hα hΓ hr hn
  exact a.normalize (region (ChamberLoopGeometry.Negative.sink hw) a
    (fun _ hy => ChamberLoopGeometry.Negative.slope_bound hw hy)) hr hΓ

end

variable {p : Params} {b : ℝ} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}

def Full {c : ChamberRight.Homoclinic p} (u : ChamberLoopGeometry.Data Γ c) : Prop :=
  u.signs ∧ ChamberBranchBridge.Result u ∧
    ∀ v : ℝ, 0 < v → p.R (-v)=0 → deriv p.R (-v)=0 → ChamberBranches.Normalize.Complete u v

/-- One nonconstant homoclinic solution at the high root suffices
for the entire normalized comparison, without an assumption on
the shape or placement of its trajectory. -/
theorem physical (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    (hsur : Surrounds Γ z) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) (a : Path p b) :
    ∃ (c : ChamberRight.Homoclinic p) (u : ChamberLoopGeometry.Data Γ c),
      p.A+c.h=b ∧ (∃ t : ℝ, c.z = fun s => a.z (s+t)) ∧
      (∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) ∧ Full u := by
  have hm : p.field.attractingFocus z := by
    obtain ⟨y,hy',hmv,⟨T,hT,hper⟩,hg⟩ := hr.periodic
    let L : Loop p.field := ⟨y,hy',hmv,T,hT,hper⟩
    exact ⟨enclosed_good (L:=L) (hg.symm ▸ hsur) heq,hsink⟩
  have hΓ := ChamberCollision.sink_cycle (Confinement.horiz p) hm hsur hr.periodic
  have ha := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn.le).1
  have hC := hp.2.1
  have hu := Confinement.upper_orbit hr.periodic hsur heq hy
  obtain ⟨c,hb,hz,hpos⟩ := geometry ha hC a hr hu
  obtain ⟨u⟩ := ChamberLoopGeometry.positive_link hp hm hy hΓ hr hn hpos
  refine ⟨c,u,hb,hz,hpos,u.pattern,ChamberBranchBridge.with_data u ha hC hr hn,?_⟩
  intro v hv hr₀ hr₁
  have hw := ChamberAscentBridge.of_return hp heq hsink hy hsur hr hn.le hv hr₀ hr₁
  exact ChamberBranches.Normalize.simultaneous u ha hC hr hn hw hr₀

theorem negative (hA : 0 < p.A) (hl : -1/2 < p.q) (hh : p.q < 0)
    (ht : 0 ≤ p.θ) (hα : 0 < p.α) (a : Path p b) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (hΓ : Γ ⊆ upperHalfPlane) :
    ∃ (c : ChamberRight.Homoclinic p) (u : ChamberLoopGeometry.Data Γ c),
      p.A+c.h=b ∧ (∃ t : ℝ, c.z = fun s => a.z (s+t)) ∧
      (∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) ∧ u.signs := by
  obtain ⟨c,hb,hz,hpos⟩ := negative_geometry hA hl hh ht hα a hr hn hΓ
  obtain ⟨u⟩ := ChamberLoopGeometry.negative_link hA hl hh ht hα hr hn hpos
  exact ⟨c,u,hb,hz,hpos,u.pattern⟩

end ChamberHomoclinic
