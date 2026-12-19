import WakeCourse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

variable {d:Site} {P:Site→Prop}
def Leaks (f:Coeff) (w:Site→Plane) (d:Site) (z:Node×ℝ):=
  Visit f z.1.2 ∧ 0<z.2 ∧ Unit w (paddle d (z.1.2,z.2)) z.1.1
def Shut (f:Coeff) (w:Site→Plane) (v d:Site) (x:ℝ):=∀ᶠ z in 𝓝 ((x,v),0),¬Leaks f w d z
theorem guarded (k:Peak v w) (h:Water v) (hs:Keel.valueS v≠0)
    (hp:∀ x,Unit w v x → Shut f w v d x):Shield P f w v d:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hl
  by_contra hn
  have hu:∀ᶠ z in (p:Filter (Site×ℝ)),∃ x,Peak (paddle d z) w ∧ Leaks f w d ((x,z.1),z.2):=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with z hz
    push Not at hz
    obtain ⟨hh,_,ht,hg,hu⟩:=hz
    obtain ⟨x,hx⟩:=hg.danger hu
    exact ⟨x,hg.toPeak,hh,ht,hx⟩
  obtain ⟨r,hr⟩:=hu.choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hh⟩:=Keel.border k ((move h d).start.mono_left hl) (hr.mono fun _ h=>⟨h.1,h.2.2.2⟩)
  have ht: Tendsto (fun z:Site×ℝ=>((r z,z.1),z.2)) p (𝓝 ((x,v),0)):=
    (hx.prodMk_nhds hi.fst_nhds).prodMk_nhds hi.snd_nhds
  obtain ⟨z,hz,he⟩:=(hr.and (ht.eventually (hp x (hh.resolve_left (fun he=>hs he.2.2))))).exists
  exact he hz.2
def pressure (w:Site→Plane) (x:ℝ) (v d:Site):=fderiv ℝ (D w) (x,v) (0,d)
theorem shut (k:Peak v w) (h:Water v) (ht:Tangent v d) (hs:0<Keel.valueS v) (ho:One f)
    (hh:Hit w v x) (hp:0<pressure w x v d):Shut f w v d x:=by
  let G(z:Node×ℝ):=(z.1.1,paddle d (z.1.2,z.2))
  have he:G ((x,v),0)=(x,v):=by simp [G]
  have hu:AnalyticAt ℝ G ((x,v),0):=by
    have hi:AnalyticAt ℝ (fun z:Node×ℝ=>(z.1.2,z.2)) ((x,v),0):=by apply ContDiffAt.analyticAt;fun_prop
    have hi:AnalyticAt ℝ (fun z:Node×ℝ=>paddle d (z.1.2,z.2)) ((x,v),0):=(move h d).reg.comp (f:=fun z:Node×ℝ=>(z.1.2,z.2)) (x:=((x,v),0)) hi
    exact (show AnalyticAt ℝ (fun z:Node×ℝ=>z.1.1) ((x,v),0) by apply ContDiffAt.analyticAt;fun_prop).prod hi
  have hd:=k.at_hit hh
  have hr:AnalyticAt ℝ (D w ∘ G) ((x,v),0):=(he.symm ▸ hd).comp hu
  have hi:=hd.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) x).prodMk (derivative h ht)) (show (x,v)=(x,paddle d (v,0)) by simp)
  have hg:=gains hr (hp.trans_eq hi.deriv.symm)
  filter_upwards [hg,continuousAt_fst.eventually (bright k h.weak hs ho hh)] with z hg he hl
  have hv:=hg hl.2.1
  change D w (z.1.1,paddle d (z.1.2,0))<D w (z.1.1,paddle d (z.1.2,z.2)) at hv
  rw [begin] at hv
  exact ((he hl.1).trans hv).ne' (sub_eq_zero.mpr hl.2.2.1.fix)
def negative (v:Site):=Keel.valueS v<0
theorem dark (h:Water v) (he:negative v):Shield P f w v d:=by
  filter_upwards [(move h d).start.eventually ((Keel.smooth_score h.high).continuousAt.eventually_lt_const he)] with z hh _ _ _ hk
  by_contra hn
  obtain ⟨_,hs⟩:=hk.danger hn
  exact hh.not_gt (sub_pos.mpr (Keel.need hk.toPeak hk.strong hs).1.2.2.2.2.2)
theorem darker (h:Water v) (ht:Tangent v d) (hc:fderiv ℝ Keel.valueS v d<0):Shield negative f w v d:=by
  have hk:=Keel.smooth_score h.high
  filter_upwards [(move h d).lower hk ((rate h ht hk).trans_lt hc)] with z hh _ he ht hk
  by_contra hn
  obtain ⟨_,hs⟩:=hk.danger hn
  exact ((hh ht).trans he).not_gt (sub_pos.mpr (Keel.need hk.toPeak hk.strong hs).1.2.2.2.2.2)
theorem shallow (h:Water v) (ha:v.2.1<Fade.start v.1.1):Shield P f w v d:=by
  have hq:0<v.1.1:=h.high.mode.2.2.1
  have hi:ContinuousAt (fun z:Site=>Fade.start z.1.1) v:=by unfold Fade.start;fun_prop (disch:=positivity)
  filter_upwards [(move h d).start.eventually (continuousAt_snd.fst.eventually_lt hi ha)] with z hz _ _ _ hk
  by_contra hn
  obtain ⟨_,hs⟩:=hk.danger hn
  exact hz.not_gt ((Fade.star hk.well.mode.1 hk.well.mode.2.2.1).mp (Keel.need hk.toPeak hk.strong hs).1.2.2.2.2.1)
end Chambers.Sct.Jump.Shoal.Wake
