import CorkLift261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin
open FourCycles Confinement Jump
variable {v:Site}
def blue (v:Site):=Shoal.High (decode v) ∧ Excess v ∧ 0<(decode v).α ∧ 2<v.2.1 ∧ mild (decode v) ∧ leave (decode v)
def snag (f:Coeff):=∃ v:Site,Fixed v ∧ blue v ∧ Shoal.Wet v ∧ JoinedIn U (reverse f) (Jump.F v)
def attach (f:Coeff):=recode (Sct.data (Chart.process f))
theorem leave_near (h:(decode v).indefinite) (ha:leave (decode v)):∀ᶠ w in 𝓝 v,leave (decode w):=by
  have hk:0<v.1.1:=h.2.2.1
  have hb:ContinuousAt (fun w:Site=>(decode w).A) v:=continuousAt_snd.fst
  exact (at_alpha hk h.1).eventually_lt (hb.mul ((at_beta hk h.1).sub
    ((continuousAt_const.add hb).mul (at_theta hk h.2.2.2)))) ha
theorem mild_near (h:(decode v).indefinite) (ha:mild (decode v)):∀ᶠ w in 𝓝 v,mild (decode w):=by
  have hk:0<v.1.1:=h.2.2.1
  have hb:ContinuousAt (fun w:Site=>(decode w).A) v:=continuousAt_snd.fst
  exact (at_alpha hk h.1).eventually_lt ((hb.mul (at_beta hk h.1)).div_const _) ha
theorem blue.near (h:blue v):∀ᶠ w in 𝓝 v,blue w:=by
  obtain ⟨a,k⟩:=Shoal.peak h.1 h.2.1
  filter_upwards [Shoal.environment k,(at_alpha k.q k.well.mode.1).eventually_const_lt h.2.2.1,
    continuousAt_snd.fst.eventually_const_lt h.2.2.2.1,(mild_near k.well.mode h.2.2.2.2.1).and (leave_near k.well.mode h.2.2.2.2.2)] with w hw ha ht he
  exact ⟨(hw ha.le).well,(hw ha.le).excess,ha,ht,he⟩
theorem capture {p:Params} (h:p.indefinite) (hp:deep p) (hn:Chambers.neutral (Bautin.model p)):blue (recode p):=by
  have hd:=deep_bound hp
  have ha:=p.A_gt hp.1
  have hk:=p.k_gt hd.1.2.1
  have hh:Shoal.High p:=⟨h,hd,by linarith only [hd.1.2.1,ha]⟩
  have he:(1+p.A)*p.θ<p.β:=by
    linarith only [hp.2,mul_pos (mul_pos (add_pos one_pos h.1) hd.1.2.2.2)
      (show 0<125*p.k-32 by linarith only [hk])]
  exact ⟨hh,he,hp.1.2.2.1,ha,clearance h hp hn⟩
theorem attach_at (h:Sct.Face f) (hb:0<(project f).B):ContinuousAt attach f:=by
  obtain ⟨w⟩:=h.positive.pos_roots hb
  let g:=Chart.process f
  have h₁:0<g 4:=hb
  have h₂:0<smallY g:=w.hs.trans_eq (speeds hb w).2.symm
  have hy:ContinuousAt smallY g:=by unfold smallY amp;fun_prop (disch:=positivity)
  have hl:ContinuousAt largeY g:=by unfold largeY amp;fun_prop (disch:=positivity)
  have hv:ContinuousAt (fun g=>recode (Sct.data g)) g:=by
    have he(i:Fin 12):ContinuousAt (fun f:Coeff=>f i) g:=(continuous_apply i).continuousAt
    exact ((he 3).prodMk ((he 5).div ((he 4).pow 2) (pow_ne_zero _ h₁.ne'))).prodMk
      ((hl.div hy h₂.ne').prodMk (((he 2).div (((he 4).pow 2).mul hy) (mul_ne_zero (pow_ne_zero _ h₁.ne') h₂.ne')).prodMk
        ((he 0).div (((he 4).mul hy).pow 2) (pow_ne_zero _ (mul_ne_zero h₁.ne' h₂.ne')))))
  exact hv.comp (f:=Chart.process) (x:=f) h.process
theorem hooked (h:Sct.Face g) (hb:0<(project g).B) (hv:blue (attach g))
    (hn:Bridge.dual g≠0) (hs:Shoal.Two f) (hj:JoinedIn U (reverse f) g):snag f:=by
  obtain ⟨w⟩:=h.positive.pos_roots hb
  rw [attach,back_data hb w] at hv
  let b:=Binest.raw (Chart.process g)
  have hp:Pushes (Chart.shear g) (Chart.offset g) g b.make:=by
    rw [Binest.make_raw (Chart.processed h.mixed h.level)];exact h.pushes
  have hq:w.params.q<1/3:=hv.1.bound.1.2.1
  have hh:Fixed (recode w.params):=⟨hq,h.nonexcept (right_ne_zero_of_mul hn) w (hq.trans (by norm_num))⟩
  have ht:0<w.change.scale:=inv_pos.mpr (mul_pos hb w.hs)
  have hk:=hp.joined (Chart.shear_direct h.mixed) hj.target_mem
  have he:=hj.trans (hk.trans (Ascend.directed_model (p:=b) w ht hk.target_mem))
  have hy:Shoal.Two (reverse f):=two_reflect hs.neg
  exact ⟨_,hh,hv,Shoal.Two.wet (hy.along he) hv.1,he⟩
theorem caught (h:Sct.Face g) (hv:¬Sct.shallow g) (hn:Chambers.neutral g) (hs:Shoal.Two f)
    (he:∃ᶠ k in 𝓝 g,k 9=0 ∧ Bridge.dual k≠0 ∧ JoinedIn U (reverse f) k):snag f:=by
  unfold Sct.shallow at hv;push Not at hv
  obtain ⟨hb,w,hw⟩:=hv
  let b:=Binest.raw (Chart.process g)
  have hp:Pushes (Chart.shear g) (Chart.offset g) g b.make:=by
    rw [Binest.make_raw (Chart.processed h.mixed h.level)];exact h.pushes
  have ht:0<w.change.scale:=inv_pos.mpr (mul_pos hb w.hs)
  have hm:=(Ascend.push_model (p:=b) w).orbital.carry_neutral (scale_neutral ht (hp.orbital.carry_neutral hn))
  have hp:blue (attach g):=by rw [attach,back_data hb w];exact capture (h.positive.indefinite w) hw hm
  have hc:ContinuousAt (fun g=>(project g).B) g:=(continuous_apply 4).continuousAt.comp h.process
  obtain ⟨k,⟨hk,hn,hj⟩,ha,hh,he⟩:=(he.and_eventually (h.near.and ((hc.eventually_const_lt hb).and
    ((attach_at h hb).eventually hp.near)))).exists
  exact hooked (ha hk) hh he hn hs hj
end Basin
end Chambers.Sct.Inlet
