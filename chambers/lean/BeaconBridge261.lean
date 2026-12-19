import BeaconRule261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
namespace Test
variable (c:Test p)
private def uu (v:ℝ×ℝ):=(c.T v.1-c.flag*(G p.q v.1*v.2/v.1))*G p.q v.1/v.1
private def vv (y:ℝ):=c.T y*(G p.q y*y)/((y-p.A)*(1+y))
private theorem vertex:c.flux f y=(f.X y*f.H y)*c.uu (y,f.X y)+(p.R y*f.H y)*c.vv y:=by
  unfold uu vv flux moveX v W;ring
private theorem vertex_limit (he:0<e) (hn:e≠p.A)
    (hs:Tendsto f.X (𝓝[Ioo l u] e) (𝓝 0)) (hv:Tendsto (fun y=>f.X y*f.H y) (𝓝[Ioo l u] e) (𝓝 0))
    (hf:Tendsto (fun y=>p.R y*f.H y) (𝓝[Ioo l u] e) (𝓝 t)):
    Tendsto (c.flux f) (𝓝[Ioo l u] e) (𝓝 (t*c.vv e)):=by
  have hT:ContinuousAt c.T e:=(c.move e he).continuousAt
  have hG:ContinuousAt (G p.q) e:=(rateG he).continuousAt
  have hn':=sub_ne_zero.mpr hn
  have h₀:ContinuousAt c.uu (e,0):=by unfold uu;fun_prop (disch:=positivity)
  have h₁:ContinuousAt c.vv e:=by unfold vv;fun_prop (disch:=positivity)
  have hi:Tendsto (fun y:ℝ=>y) (𝓝[Ioo l u] e) (𝓝 e):=continuousWithinAt_id
  have hk:=(hv.mul (h₀.tendsto.comp (hi.prodMk_nhds hs))).add (hf.mul (h₁.tendsto.comp hi))
  simp only [zero_mul,zero_add] at hk
  exact hk.congr' (Eventually.of_forall fun x=>c.vertex.symm)
private theorem saddle (he:0<e) (hn:e≠p.A) (h:f.Saddle p l u e):
    Tendsto (c.flux f) (𝓝[Ioo l u] e) (𝓝 0):=by
  simpa using c.vertex_limit he hn h.speed h.velocity h.force
private theorem turn (hp:Range p) (he:0<e) (hn:e≠p.A) (hh:f.Turn l u e h):
    Tendsto (c.flux f) (𝓝[Ioo l u] e) (𝓝 (p.R e*h*c.vv e)):=by
  have hR:ContinuousAt p.R e:=by have :=hp.qpos;unfold Params.R Params.xNull;fun_prop (disch:=positivity)
  exact c.vertex_limit he hn hh.speed (by simpa using hh.speed.mul hh.common)
    (hR.continuousWithinAt.tendsto.mul hh.common)
def prim (f g:Branch) (y:ℝ):=c.join f y-c.join g y
theorem outside (hf:f.Curve p l u) (hg:g.Curve p l u) (hl:p.A∈Ioo l u) (hy:y∉Ioo l u):
    c.prim f g y=c.η*base p y*E f g p.A:=by
  have hn:y≠p.A:=fun h=>hy (h.symm ▸ hl)
  unfold prim join
  rw [dslope_of_ne _ hn,dslope_of_ne _ hn,slope_def_field,slope_def_field,hf.outside _ hy,hg.outside _ hy]
  unfold base B E;ring
theorem endpoint (hp:Range p) (he:0<e) (hn:e≠p.A) (hh:End p f g l u e)
    (hf:f.Curve p l u) (hg:g.Curve p l u) (hl:p.A∈Ioo l u) (ho:e∉Ioo l u):
    ContinuousAt (c.prim f g) e:=by
  have h:Tendsto (fun y=>c.flux f y-c.flux g y) (𝓝[Ioo l u] e) (𝓝 0):=by
    rcases hh with ⟨_,hf,hg⟩|⟨hf,hg⟩
    · simpa using (c.turn hp he hn hf).sub (c.turn hp he hn hg)
    simpa using (c.saddle he hn hf).sub (c.saddle he hn hg)
  have hc:ContinuousAt (fun y=>c.η*base p y*E f g p.A) e:=
    (continuousAt_const.mul (bderiv (q:=shift p.q) he hn).continuousAt).mul continuousAt_const
  have hi:ContinuousWithinAt (c.prim f g) (Ioo l u) e:=by
    unfold ContinuousWithinAt
    rw [c.outside hf hg hl ho]
    have ht:=h.add (hc.continuousWithinAt (s:=Ioo l u))
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [(eventually_gt_nhds he).filter_mono nhdsWithin_le_nhds,
      (eventually_ne_nhds hn).filter_mono nhdsWithin_le_nhds] with y hy ha
    rw [prim,c.reveal hp hy ha,c.reveal hp hy ha];unfold E;ring
  have hx:ContinuousWithinAt (c.prim f g) (Ioo l u)ᶜ e:=
    hc.continuousWithinAt.congr_of_mem (fun _ hy=>c.outside hf hg hl hy) ho
  simpa only [union_compl_self,continuousWithinAt_univ] using hi.union hx
theorem here (hp:Range p) (hm:f.Motion p p.A):ContinuousAt (c.join f) p.A:=by
  have ha:=hp.apos
  have hh:=hp.qpos
  have hT: DifferentiableAt ℝ c.T p.A:=(c.move p.A ha).differentiableAt
  have hG: DifferentiableAt ℝ (G p.q) p.A:=(rateG ha).differentiableAt
  have hn:DifferentiableAt ℝ c.nom p.A:=by
    unfold nom Params.R Params.xNull;fun_prop (disch:=positivity)
  have hs:ContinuousAt c.smooth p.A:=continuousAt_dslope_same.mpr hn
  have hx:ContinuousAt (c.moveX f) p.A:=
    (hT.continuousAt.mul (rateX ha hm).1.continuousAt).sub (continuousAt_const.mul ((rateX ha hm).1.continuousAt.pow 2))
  exact ((hx.add hs).mul hm.adjoint.continuousAt).sub
    ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl ha.ne'))).mul
      (continuousAt_dslope_same.mpr hm.adjoint.differentiableAt))
end Test

end Chambers.Rock.Beacon
