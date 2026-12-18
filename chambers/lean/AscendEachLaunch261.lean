import AscendEachMotor261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

open scoped ContDiff
variable {d : Base}

def L (d : Base) (w : Base × ℝ) := w.1+w.2 • d
@[simp] theorem L₀ (d v : Base) : L d (v,0)=v := by simp [L]
theorem L_reg (d : Base) : ContDiff ℝ ω (L d) := by unfold L;fun_prop
theorem L_rate (d v : Base) (t : ℝ) : HasDerivAt (fun s=>L d (v,s)) d t := by
  simpa [L] using ((hasDerivAt_id' t).smul_const d).const_add v

def effect (p : Params) (d : Base) := d.1*slack p-(p.C+(1+p.q)*p.t^2)*d.1-d.2.1
def buoy (p : Params) (d : Base) := (2*p.C*p.A+p.e)*d.1+p.A*d.2.1+d.2.2

structure Down (p : Params) (d : Base) : Prop where
  direction : d.1≤0
  gain : Gain p d
  drops : effect p d<0
  heat : 0<p.R p.A ∨ 0<buoy p d

theorem drops {f : ℝ → Base} (hf : HasDerivAt f d 0) (hz : f 0=base p)
    (hw : LargerSide p) (he : effect p d<0) : ∀ᶠt in 𝓝[>] (0:ℝ),mass (fit p (f t))<mass p := by
  have hA : HasDerivAt (fun t=>(f t).1) d.1 0 := hf.fst
  have he' : HasDerivAt (fun t=>(f t).2.1) d.2.1 0 := hf.snd.fst
  let k := p.C+(1+p.q)*p.t^2
  have hr := (((hA.const_sub 1).const_mul k).fun_sub he').div_const (-p.θ)
  have hm : HasDerivAt (fun t=>mass (fit p (f t))) (Real.exp p.A*effect p d/(-p.θ)) 0 := by
    apply (hA.exp.fun_mul hr).congr_deriv
    rw [hz]
    unfold effect slack Shelf.red base k;ring
  simpa only [hz,original] using decrease_zero hm (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.exp_pos _) he) (neg_pos.mpr hw.theta))

theorem buoy_rate {f : ℝ → Base} (hf : HasDerivAt f d 0) (hz : f 0=base p) :
    HasDerivAt (fun t=> height p (f t)) (buoy p d) 0 := by
  have hA : HasDerivAt (fun t=>(f t).1) d.1 0 := hf.fst
  have he' : HasDerivAt (fun t=>(f t).2.1) d.2.1 0 := hf.snd.fst
  have hj : HasDerivAt (fun t=>(f t).2.2) d.2.2 0 := hf.snd.snd
  apply (hj.fun_sub ((hA.fun_mul ((hA.const_mul p.C).fun_add he')).const_sub
    ((1+p.q)*p.t^2))).congr_deriv
  rw [hz];unfold buoy base;ring

theorem gain_near (hw : LargerSide p) (hg : Gain p d) : ∀ᶠv in 𝓝 (base p),Gain (fit p v) d := by
  have hA := hw.pos
  have hr : ContinuousAt (fun v=> Bautin.Sky.Press.V (fit p v)) (base p) := by
    simp only [Bautin.Sky.Press.V,Variation.b₀,Variation.lam,Params.direction,Params.k,Params.t,fit,base]
    fun_prop (disch:=positivity)
  exact ((continuousAt_const.mul hr.snd.fst).eventually_lt (hr.fst.mul continuousAt_const) hg.1).and
    ((hr.fst.mul continuousAt_const).eventually_lt (continuousAt_const.mul hr.snd.snd) hg.2)

theorem Down.warm (h : Down p d) (hw : LargerSide p) :
    ∀ᶠw in 𝓝 (base p,(0:ℝ)),0<w.2 → 0<height p w.1 → 0<height p (L d w) := by
  have hu : AnalyticAt ℝ (fun w=>height p (L d w)) (base p,0) := by
    apply ContDiffAt.analyticAt
    unfold height Ascend.ceiling L;fun_prop
  rcases h.heat with ht|ht
  · have hk : 0<height p (L d (base p,0)) := by rw [L₀,←height_eq hw.hp];exact ht
    exact (hu.continuousAt.eventually_mem (Ioi_mem_nhds hk)).mono fun _ h _ _=>h
  have hv := buoy_rate (L_rate d (base p) 0) (L₀ d (base p))
  filter_upwards [strict_step hu (hv.deriv.trans_gt ht)] with w hs ht hh
  rw [L₀] at hs
  exact hh.trans (hs ht)

def Shield (p : Params) (K : Set Base) (d : Base) :=
  ∀ᶠw in 𝓝 (base p,(0:ℝ)), w.1∈K → 0<w.2 → ¬Danger (fit p (L d w))

theorem Minimal.launch {K : Set Base} (h : Minimal x p) (hK : base p∈closure K) (hS : K⊆slice x p)
    (hd : Down p d) (hp : Shield p K d) : False := by
  let hw := h.alert.close.side
  have he : Tendsto (L d) (𝓝 (base p,0)) (𝓝 (base p)) := by simpa only [L₀] using (L_reg d).continuous.tendsto (base p,0)
  refine h.descend hK (L d) (L₀ d _) (Eventually.of_forall fun _=>(L_reg d).continuous.continuousAt)
    (Eventually.of_forall fun v hv=>by rw [L₀];exact hS hv) ?_ (drops (L_rate _ _ 0) (L₀ _ _) hw hd.drops)
  filter_upwards [he.eventually (gain_near hw hd.gain),hd.warm hw,hp] with w hg hh hp hv ht
  have hs := (hS hv).1
  refine ⟨⟨d,L_rate _ _ _,hg⟩,?_,hh ht ((height_eq hs.toLargerSide.hp).symm.trans_gt hs.top),hp hv ht⟩
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change w.1.1+w.2*d.1≤w.1.1+(t+w.2)*d.1
  linarith only [mul_nonneg_of_nonpos_of_nonpos ht.le hd.direction]

end Chambers.Ascend.Duets.OneEach
