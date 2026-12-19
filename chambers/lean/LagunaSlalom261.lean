import LagunaDrift261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar.Break.Vary
open Cut
variable (a j k' e:ℝ) {z:ℝ→Plane} {q:ℝ} {r:Plane}
theorem J_diff (hx:HasDerivAt z r q):HasDerivAt (J a j k' e ∘ z) (DJ a j k' e (z q) r) q:=by
  have h₁:HasDerivAt (fun x=>(z x).1) r.1 q:=hx.fst
  have h₂:HasDerivAt (fun x=>(z x).2) r.2 q:=hx.snd
  have ht:HasDerivAt (fun x=>u j (z x)) (u j r) q:=h₁.sub (h₂.const_mul j)
  have hw:HasDerivAt (fun x=>v j (z x)) (v j r) q:=h₂.add (h₁.const_mul j)
  have hu:HasDerivAt (fun x=>U a j (z x)) (DU a j (z q) r) q:=by
    apply (((ht.pow 2).const_mul (a*j)).sub (((ht.const_mul (a-1)).const_add 1).mul hw)).congr_deriv
    simp [DU,divg,χ];ring
  have hv:HasDerivAt (fun x=>Q j (z x)) (DQ j (z q) r) q:=by
    apply (ht.mul (ht.const_sub 1)).congr_deriv
    simp [DQ];ring
  have hb:HasDerivAt (fun x=>scalar a j e (u j (z x)) (v j (z x)))
      (Dscore a j e (u j (z q)) (v j (z q)) (u j r) (v j r)) q:=by
    have hh:=(ht.const_sub 1).pow 2
    have hd:=hh.mul ((ht.const_mul (a+1)).add_const 1)
    have hc:=((hw.const_mul (2*a+1)).const_sub (2*j*a)).sub ((ht.const_mul e).mul hh)
    apply (hd.sub (hc.mul hu)).congr_deriv
    simp [Dscore,tiltC,DU,U];ring
  apply ((hb.sub (((h₁.mul hu).add (h₂.mul hv)).const_mul ((dj a j-k')))).div_const (1+j^2)).congr_deriv
  unfold DJ;ring
theorem djet (h:den a j p≠0):
    wedge (reaction (P a j) (jet a j k' e) (stage (drive a j k')) p) (vel (P a j).W p)=main a j k' e p:=by
  let H:=P a j
  let x:=Flux.ray p (Glide.F H p)
  have hx:x 0=p:=by simp [x,Flux.ray]
  have hp:HasDerivAt x (Glide.F H p) 0:=Flux.ray_deriv ..
  have hd:=((smooth a j k' e h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hx.symm
  have hc:Continuous (den a j):=by unfold den U horiz χ u v;fun_prop
  have he:(fun v=>wedge (jet a j k' e (x v)) (Glide.F H (x v))) =ᶠ[𝓝 0] J a j k' e ∘ x:=by
    filter_upwards [(hc.continuousAt.comp hp.continuousAt).eventually_ne (show den a j (x 0)≠0 by rwa [hx])] with t hz
    exact jet_id a j k' e hz
  have hq:=(Flux.wedge_rate hd (Glide.F_diff H hp)).unique ((J_diff a j k' e hp).congr_of_eventuallyEq he)
  simp only [comp_apply,hx] at hq
  have hr:=Glide.trace H p (jet a j k' e p) (Glide.F H p)
  unfold H at hr hq
  rw [jet_id a j k' e h] at hr
  rw [stage_reaction,Glide.force,Glide.derivative,←identity a j k' e p]
  unfold wedge FourCycles.wedge at *
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  linear_combination hq-hr
variable {a j}
theorem point (ha:3<a) (hj:0<j) (hk:0≤k') (hl:k'<(a-3)*j):vertical (P a j) (jet a j k' e (1,0)):=by
  have hv:=zone (show 0<a by linarith only [ha]) hj
  have ht:0<((a-3)*j-k')/(1+j^2):=div_pos (sub_pos.mpr hl) (by positivity)
  rw [peg]
  unfold vertical back
  simp only [zero_add,mul_zero,sub_zero,mul_div_assoc]
  exact ⟨ht,mul_lt_mul_of_pos_right hv.1 ht,mul_lt_mul_of_pos_right hv.2 ht⟩
theorem enough (ha:3<a) (hj:0<j) (hk:0≤k') (hl:k'<(a-3)*j):∃e,∀p∈Hold.sky (P a j),0<amount a j k' e p:=by
  have hh:=air ha hj
  have hv:∀ᶠ e in 𝓝 (0:ℝ),∀p∈Hold.sky (P a j),0<e → 0<amount a j k' e p:=by
    apply (Hold.Coast.sky_compact hh.high).eventually_forall_of_forall_eventually
    intro p hp
    have ht:=zone (show 0<a by linarith only [ha]) hj
    have hu:u j p≤1:=(Hold.sky_angle hp).weak ht.1 ht.2
    have ha':0<a*((a-3)*j-k'*u j p):=mul_pos (by linarith only [ha])
      (sub_pos.mpr (lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left hu hk]) hl))
    rcases eq_or_ne (u j p) 0 with hz|hz
    · have hn:U a j p≠0:=by
        intro h;apply den_free a j (hh.ne hp);simp [den,hz,h]
      have hb:0<bonus a j (u j p) (v j p):=by
        have h:=sq_pos_of_ne_zero hn
        simpa [U,bonus,hz] using h
      have hc:Continuous (fun z:ℝ×Plane=>bonus a j (u j z.2) (v j z.2)):=by unfold bonus horiz χ vert u v;fun_prop
      have hd:Continuous (fun z:ℝ×Plane=>a*((a-3)*j-k'*u j z.2)):=by unfold u;fun_prop
      filter_upwards [(hc.continuousAt (x:=(0,p))).eventually_const_lt hb,
        (hd.continuousAt (x:=(0,p))).eventually_const_lt ha'] with z hu hd hz
      exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (sq_nonneg _)) (mul_pos hz hu)
    have hb:0<amount a j k' 0 p:=by unfold amount gain;rw [zero_mul,add_zero];exact mul_pos ha' (sq_pos_of_ne_zero hz)
    have hc:Continuous (fun z:ℝ×Plane=>amount a j k' z.1 z.2):=by unfold amount gain bonus horiz χ vert u v;fun_prop
    exact ((hc.continuousAt (x:=(0,p))).eventually_const_lt hb).mono fun _ hw _=>hw
  obtain ⟨e,he,hg⟩:=(eventually_mem_nhdsWithin.and (hv.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨e,fun _ hp=>hg _ hp he⟩
theorem pressure (ha:3<a) (hj:0<j) (hk:0≤k') (hl:k'<(a-3)*j):Pressure (P a j) (drive a j k'):=by
  have hh:=air ha hj
  obtain ⟨e,he⟩:=enough k' ha hj hk hl
  have hp:=point k' e ha hj hk hl
  have hz:(1,0)≠(0:Plane):=by intro h;simpa using congrArg Prod.fst h
  apply hh.pressure hp (smooth _ _ _ _ (den_free a j hz))
  intro p hx
  have hd:=den_free a j (hh.ne hx)
  refine ⟨smooth _ _ _ _ hd,?_⟩
  rcases eq_or_ne p (1,0) with rfl|hn
  · rw [peg_reaction];exact hp.corner hh.pos
  left;rw [djet _ _ _ _ hd]
  have h:=zone (show 0<a from hh.pos) hj
  exact div_pos (mul_pos (sub_pos.mpr ((Hold.sky_angle hx).strict hn h.1 h.2)) (he _ hx)) (by positivity)
end Lagoon.Bar.Break.Vary
end Chambers.Sct.Inlet
