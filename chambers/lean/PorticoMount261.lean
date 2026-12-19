import PorticoWing261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V W:Plane→Plane} {d:Coeff} {Z:Plane→ℝ} {k:Key} {R:ℝ}
namespace Glide
variable (h:Glide f d K V W) (e:Guard f K)
include h e
lemma point (ht:t∈Icc (0:ℝ) 1):∀ᶠa:Patch in 𝓝 ((0,d),t,p),∀w,
    (winged V W a.1 a.2.1 a.2.2,w)∈Portico.cone f K→
    0<wedge (guide f (flight V W a.2.1) a.1 a.2.2) w ∧ 0<wedge w (fderiv ℝ (winged V W a.1 a.2.1) a.2.2 (-a.2.2)):=by
  let A:=fun a:Patch=>winged V W a.1 a.2.1 a.2.2
  let B:=fun a:Patch=>guide f (flight V W a.2.1) a.1 a.2.2
  let D:=fun a:Patch=>fderiv ℝ (winged V W a.1 a.2.1) a.2.2 (-a.2.2)
  have hh:∀ᶠa:Patch in 𝓝 ((0,d),t,p),∀z∈Portico.cone f K,A a=z.1→0<wedge (B a) z.2 ∧ 0<wedge z.2 (D a):=by
    apply (compact_cone e).eventually_forall_of_forall_eventually
    rintro ⟨q,w⟩ ha
    by_cases hn:p=q
    swap
    · have hv:Continuous (fun x:Patch×(Plane×Plane)=>A x.1):=h.cp.comp continuous_fst
      have hk:∀ᶠx:Patch×(Plane×Plane) in 𝓝 (((0,d),t,p),q,w),A x.1≠x.2.1:=(isOpen_ne_fun hv continuous_snd.fst).mem_nhds (by simpa [A,winged] using hn)
      exact hk.mono fun _ h he=>(h he).elim
    subst q
    have hB:Continuous (fun x:Patch×(Plane×Plane)=>wedge (B x.1) x.2.2):=by
      have hb:Continuous B:=h.cg;unfold wedge;fun_prop
    have hD:Continuous (fun x:Patch×(Plane×Plane)=>wedge x.2.2 (D x.1)):=by
      have hd:Continuous D:=h.cr;unfold wedge;fun_prop
    have hb:0<wedge (B ((0,d),t,p)) w:=by simpa [B] using h.pressure ht ha
    have hd:0<wedge w (D ((0,d),t,p)):=by
      have he:=cone_pos e ha
      change 0<wedge w (fderiv ℝ (warp (flight V W t) 0) p (-p))
      rw [warp_eq ((h.smooth _).differentiable one_ne_zero _),zero_smul,add_zero]
      simp [wedge] at he ⊢;linarith only [he]
    filter_upwards [(hB.tendsto (((0,d),t,p),p,w)).eventually_const_lt hb,(hD.tendsto (((0,d),t,p),p,w)).eventually_const_lt hd] with x ha hb _
    exact ⟨ha,hb⟩
  exact hh.mono fun _ hi _ ht=>hi _ ht rfl
lemma mount (hf:(zeros f).Finite) (hw:closure (inner K)⊆Metric.ball (0:Plane) R):
    ∀ᶠk in 𝓝 ((0,d):Key),0<k.1→∀t∈Icc (0:ℝ) 1,Tent f (path f k) K (winged V W k t) R:=by
  have hm:∀ᶠk in 𝓝 ((0,d):Key),∀x∈Icc (0:ℝ) 1×ˢMetric.closedBall (0:Plane) R,0<k.1→
      winged V W k x.1 x.2∈closure (inner K)→ x.2∈Metric.ball 0 R ∧
      Tilt f K (winged V W k x.1 x.2) (fderiv ℝ (winged V W k x.1) x.2 (vel (path f k) x.2)) ∧
      Tilt f K (winged V W k x.1 x.2) (fderiv ℝ (winged V W k x.1) x.2 (-x.2)):=by
    apply (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    rintro ⟨t,p⟩ ⟨ht,_⟩
    by_cases hh:p∈closure (inner K)
    swap
    · have hn:winged V W (0,d) t p∈(closure (inner K))ᶜ:=by simpa [winged] using hh
      exact ((h.cp.tendsto ((0,d),t,p)).eventually (isClosed_closure.isOpen_compl.mem_nhds hn)).mono fun _ h _ he=>(h he).elim
    filter_upwards [h.point e ht,(continuous_snd.snd.tendsto (((0,d):Key),t,p)).eventually (Metric.isOpen_ball.mem_nhds (hw hh))] with a ha hb ht _
    refine ⟨hb,fun w hq=>?_,fun w hq=>(ha w hq).2⟩
    have hi:=mul_pos ht (ha w hq).1
    unfold winged
    rw [guide_eq ((h.smooth _).differentiable one_ne_zero _)]
    have hz:vel f (warp (flight V W a.2.1) a.1.1 a.2.2)= ‖vel f (winged V W a.1 a.2.1 a.2.2)‖ • w:=(geometry e hq).2.2.1
    rw [hz]
    simp [wedge] at hi ⊢;linarith only [hi]
  filter_upwards [hm] with k hk ht t hh
  have he (p) (hp:p∈hold (winged V W k t) R K):=hk (t,p) ⟨hh,hp.1⟩ ht hp.2
  exact ⟨e,hf,fun p _=>h.warp_D _ _ p,fun _ hp=>(he _ hp).1,fun _ hp _=>(he _ hp).2.1,fun _ hp _=>(he _ hp).2.2⟩
end Glide
end Chambers.Portico
