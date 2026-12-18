import ShoalRain261
import StrandWeakSlide261

/-! Continuation when the opposite minimum must be
    made strictly negative. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open Fade (Move)
open ChamberTimeIntegral (Column)
variable {go:Site×ℝ→Site} {X:Column}
def Damp (v:Site):=∃ y∈Icc (-1) 0,Rpoly (decode v) y≤0
theorem poly_smooth (hq:0<v.1.1):ContinuousAt (fun z:Site×ℝ=>Rpoly (decode z.1) z.2) (v,y):=by
  unfold Rpoly c₁ c₂ Params.t decode
  fun_prop (disch:=positivity)
theorem Wet.damp (h:Wet v) (k:High (decode v)):Damp v:=by
  obtain ⟨y,hy,hr⟩:=h
  have hl: -1<y:=lt_of_not_ge fun he=>hr.not_gt (k.low he)
  exact ⟨y,⟨hl.le,hy.le⟩,by rw [Rpoly_eq _ hy.ne];exact mul_nonpos_of_nonpos_of_nonneg hr.le (sq_nonneg _)⟩
theorem Damp.limit (h:∃ᶠ w in 𝓝 v,Damp w) (hq:0<v.1.1):Damp v:=by
  by_contra hn
  have he:∀ᶠ w in 𝓝 v,∀ y∈Icc (-1) 0,0<Rpoly (decode w) y:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    exact (poly_smooth (y:=y) hq).eventually_const_lt (lt_of_not_ge fun he=>hn ⟨y,hy,he⟩)
  obtain ⟨_,⟨y,hy,h⟩,he⟩:=(h.and_eventually he).exists
  exact h.not_gt (he _ hy)
theorem Bed.damp (h:Bed f u) (hv:v∈shell f u):Damp v:=
  Damp.limit ((mem_closure_iff_frequently.mp hv).mono fun _ hh=>hh.2.2.1.2.2.2.1.damp hh.2.2.1.2.1)
    (h.upper hv).2.2.1
theorem High.poly (h:High (decode v)) (hy:y≤0) (he:Rpoly (decode v) y≤0):y<0 ∧ (decode v).R y≤0:=by
  have hh:0<Rpoly (decode v) 0:=by simpa [Rpoly] using h.signs.2.2
  have hn:y<0:=hy.lt_of_ne (fun e=>hh.not_ge (e ▸ he))
  rw [Rpoly_eq _ hn.ne] at he
  exact ⟨hn,nonpos_of_mul_nonpos_left he (sq_pos_of_neg hn)⟩
theorem High.well (h:High (decode v)) (he:¬Wet v):Well (decode v):=
  ⟨h.mode,h.bound,fun y hy=>le_of_not_gt fun hh=>he ⟨y,hy,hh⟩⟩
theorem Damp.wall (h:Damp v) (hw:High (decode v)) (he:¬Wet v):∃ y,Wall (decode v) y:=by
  obtain ⟨t,ht,hr⟩:=h
  obtain ⟨hy,hn⟩:=hw.poly ht.2 hr
  exact ⟨-t,neg_pos.mpr hy,by rw [neg_neg];exact le_antisymm hn ((hw.well he).opposite t hy)⟩
def Falling (v:Site) (go:Site×ℝ→Site):=¬Wet v → ∀ y:ℝ,y<0 → (decode v).R y=0 →
    deriv (fun t=>(decode (go (v,t))).R y) 0<0
theorem decrease (k:Move v go) (hq:0<v.1.1) (hy:y<0) (he:deriv (fun t=>(decode (go (v,t))).R y) 0<0):
    ∀ᶠ z:(Site×ℝ)×ℝ in 𝓝 ((v,0),y),0<z.1.2 → (decode (go z.1)).R z.2 < (decode z.1.1).R z.2:=by
  let W(z:(Site×ℝ)×ℝ):=(z.1.1,z.2)
  let H(z:(Site×ℝ)×ℝ):=(decode (go (W z))).R z.1.2
  have hm:AnalyticAt ℝ W ((v,y),0):=by unfold W;apply ContDiffAt.analyticAt;fun_prop
  have hl:AnalyticAt ℝ (fun z=>(go (W z),z.1.2)) ((v,y),0):=
    (k.reg.comp (f:=W) (x:=((v,y),0)) hm).prod (by apply ContDiffAt.analyticAt;fun_prop)
  have ha:AnalyticAt ℝ (fun z:Site×ℝ=>(decode z.1).R z.2) (go (v,0),y):=by
    rw [k.home];have hn:=hy.ne
    unfold Params.R Params.xNull decode
    apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
  have hb:AnalyticAt ℝ H ((v,y),0):=ha.comp (f:=fun z=>(go (W z),z.1.2)) (x:=((v,y),0)) hl
  have hc:ContinuousAt (fun z:(Site×ℝ)×ℝ=>((z.1.1,z.2),z.1.2)) ((v,0),y):=by fun_prop
  filter_upwards [hc.eventually (gains hb.neg (by simpa [H,W] using neg_pos.mpr he)),continuousAt_fst.fst.eventually k.begin] with z ht hi hp
  have hh:=neg_lt_neg_iff.mp (ht hp)
  change (decode (go z.1)).R z.2 < (decode (go (z.1.1,0))).R z.2 at hh
  rwa [hi] at hh


theorem descends (k:Move v go) (hi:Falling v go) (h:High (decode v)):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Damp z.1 → 0<z.2 → Wet (go z):=by
  have hq:0<v.1.1:=h.mode.2.2.1
  by_cases hh:Wet v
  · exact (k.start.eventually (hh.near hq)).mono fun _ he _ _=>he
  have hp:∀ᶠ z:Site×ℝ in 𝓝 (v,0),∀ y∈Icc (-1) 0,Rpoly (decode z.1) y≤0 → 0<z.2 → Wet (go z):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    rcases le_or_gt (Rpoly (decode v) y) 0 with he|he
    swap
    · have ht:ContinuousAt (fun z:(Site×ℝ)×ℝ=>(z.1.1,z.2)) ((v,0),y):=by fun_prop
      filter_upwards [ht.eventually ((poly_smooth hq).eventually_const_lt he)] with z hk he
      exact (hk.not_ge he).elim
    obtain ⟨hy,he⟩:=h.poly hy.2 he
    filter_upwards [decrease k hq hy (hi hh _ hy (he.antisymm ((h.well hh).opposite y hy))),
      continuousAt_snd.eventually_lt_const hy] with z ht hy he hp
    rw [Rpoly_eq _ hy.ne] at he
    exact ⟨_,hy,(ht hp).trans_le (nonpos_of_mul_nonpos_left he (sq_pos_of_neg hy))⟩
  filter_upwards [hp] with z ht hd
  obtain ⟨y,hy,hp⟩:=hd
  exact ht y hy hp
end Chambers.Sct.Jump.Shoal
