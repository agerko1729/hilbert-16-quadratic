import QuayMap261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Chambers.Affine Rock.Marina
variable {L:Matrix2} {q B C:ℝ}
open Sct.Jump (F)
variable (w:(Tests.chart (Rock.Marina.raw q B C L)).Roots)
theorem lift_close (h:Beach f q B C L) (hn:w.change.scale<0):
    Sct.Jump.Close (trans f) (code w.params):=by
  let p:=Rock.Marina.raw q B C L
  obtain ⟨hB',hN⟩:=positive_N (R:=p) w hn
  have hB:B<0:=hB'
  have hcont:Continuous (fun z:Matrix2=>(Rock.Marina.raw q B C z).N):=by
    unfold Offset.Raw.N Rock.Marina.raw Rock.loose poly;fun_prop
  have hlim:Tendsto (Sct.Jump.site ∘ lifted q B C) (𝓝 L) (𝓝 (code w.params)):=by
    have hi:=site_info (R:=p) w
    have hh:ContinuousAt Sct.Jump.site (lifted q B C L):=hi.1
    have he:Sct.Jump.site (lifted q B C L)=code w.params:=hi.2
    rw [←he];exact (hh.comp lift_cont.continuousAt).tendsto
  apply hlim.frequently
  refine ((mem_closure_iff_frequently.mp h.close).and_eventually (hcont.continuousAt.eventually_const_lt hN)).mono ?_
  rintro z ⟨hz,hg⟩
  have hj:=hz.2.trans ((Rock.Marina.slide q B C z).joined id_pos hz.2.target_mem)
  exact negative_join (R:=Rock.Marina.raw q B C z) hg hB hj
end Chambers.Quay
