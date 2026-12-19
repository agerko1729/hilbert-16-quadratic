import WakeFloat261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Chambers.Affine Inlet.Basin
theorem found (h:a.Side) (hs:Shore (recode a.data)) (ha:Sheet.Bowing.approach a f):See (reverse f) (recode a.data):=by
  let g:=a.F 0
  have he:Sct.Face g:=h.good.range 0
  have ht:Tendsto reverse (𝓝 (reverse g)) (𝓝 g):=by simpa only [reverse_twice] using reverse_cont.tendsto (reverse g)
  obtain ⟨B,H,hH,hb⟩:=Bridge.align (show Pushes Id2 0 g g by simpa only [change_id] using change_spec Id2 0 g id_pos.ne') id_pos he.level he.sector.infty.1
  have hp:0<(project g).B:=by rw [show g=a.F 0 from rfl,a.pr];simpa [Sheet.chart] using h.bp
  obtain ⟨w,hw⟩:=a.rootdata h.good.leading h.bp
  have h₁:attach g=recode a.data:=by rw [attach,back_data hp w,hw]
  have h₂:ContinuousAt (fun g=>(project g).B) g:=(continuous_apply 4).continuousAt.comp he.process
  have h₃:Tendsto attach (𝓝 g) (𝓝 (recode a.data)):=h₁ ▸ attach_at he hp
  have hv:∀ᶠ z in 𝓝 a.ash,z∈Hopf.plus → JoinedIn U f z → Visit (reverse f) (attach (H (reverse z))):=by
    filter_upwards [ht.eventually hb,(hH.comp ht).eventually he.near,
      (hH.comp ht).eventually (h₂.eventually_const_lt hp),((h₃.comp hH).comp ht).eventually hs.near]
      with k hh hq hk hu hP hj
    obtain ⟨hd,hr,hl⟩:=hh
    have hj:=reverse_joins hj
    have hz:vel (H (reverse k)) 0=0:=by simpa only [act_zero,add_zero,(Hold.reverse_base _).mpr hP.1] using hr.forward 0
    have hm:tr (H (reverse k)) 0<0:=by
      have ht:tr (reverse k) 0<0:=by rw [reverse_tr];exact neg_neg_of_pos hP.2
      simpa only [act_zero,add_zero] using (hr.eigenvalues 0).1.trans_lt ht
    obtain ⟨hy,hj⟩:=anchor (hq hl) hk hz hm (hj.trans (hr.joined hd hj.target_mem))
    exact ⟨hu hy,hj⟩
  exact ((h₃.comp hH).comp ht).frequently ((ha.and_eventually hv).mono fun _ hz=>hz.2 hz.1.1 hz.1.2)
theorem offer (h:Sheet.Bowing.gloom f):∃v,Shore v ∧ See (reverse f) v:=by
  obtain ⟨a,h,hv,_,ha,hq⟩:=h
  have hs:=Gauge.shore h hv hq
  exact ⟨_,hs,found h hs ha⟩
end Chambers.Sct.Jump.Shoal.Wake
