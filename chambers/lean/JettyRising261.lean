import JettyWay261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}
namespace Dock
open Vale (Pin)
open Vale.Germ (tuned)
open Sct.Jump.Fade (cap canvas)
variable (h:Dock p) {a:Site→Plane} (ha:Pin p (Ascend.vertex p) a)
  {H:Signed (field (model p)) (Ascend.vertex p)}
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
variable {f:Coeff}
open Sct.Jump.Fade.Patch (rise)
open Sct.Jump.Wire.Flex (Panel)
open ChamberWeakPath (curve)
variable (X:ℝ)

namespace Solve
variable (s:Solve a H) {X}
include h ha
theorem route (d:Way p X) (hf:Label f p):
    ∀ᶠ z:Key×ℝ in 𝓝 (point p,0),ContinuousAt (s.view ∘ slide X) z ∧ ContinuousAt (Sct.Jump.F ∘ s.go X) z ∧
      (s.Good f z.1 → 0<z.2 → Shoots (s.view (slide X z)) ∧ F (s.go X z)∈U):=by
  filter_upwards [(flows X).eventually (s.ready h ha),s.regular h ha d hf] with z he hr
  have hu:ContinuousAt (slide X) z:=(smooth X).continuous.continuousAt
  exact ⟨he.1.comp hu,he.2.1.comp hu,fun hw ht=>⟨(he.2.2 (stays X _ _ hw.1)).1,hr hw ht⟩⟩
include s in
theorem advance (d:Way p X) (hf:Label f p):∀ᶠ t in 𝓝[>] (0:ℝ),Label f (curve p X t):=by
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration (s.route h ha d hf)
  filter_upwards [Ioo_mem_nhdsGT hT,(s.travels h ha X).filter_mono nhdsWithin_le_nhds] with t ht heq
  have ht':t∈Icc (0:ℝ) T:=⟨ht.1.le,ht.2.le⟩
  have hz:0∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have hc:ContinuousAt (fun w:Key=>s.view (slide X (w,t))) (point p):=
    (he.self_of_nhds _ ht').1.comp (f:=fun w:Key=>(w,t)) (x:=point p) (continuousAt_id.prodMk continuousAt_const)
  refine ⟨hf.1,?_⟩
  rw [←heq]
  apply mem_closure_iff_frequently.mpr
  apply hc.tendsto.frequently
  refine ((s.frequent h ha hf).and_eventually he).mono ?_
  rintro w ⟨hw,hh⟩
  let L(z:ℝ):=F (s.go X (w,z))
  have h₀:L 0=F (s.map w):=by simp [L]
  have hj:=hw.2
  have hg:ContinuousOn L (Icc 0 T):=fun s hs=>
    ((hh s hs).2.1.comp (f:=fun t:ℝ=>(w,t)) (x:=s) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hp:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,hz⟩).image' hg
  have hi:L '' Icc 0 T ⊆ U:=by
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.1.eq_or_lt with he|he
    · rw [←he,h₀];exact hj.target_mem
    exact ((hh _ hu).2.2 hw he).2
  rw [←h₀] at hj
  exact ⟨((hh _ ht').2.2 hw ht.1).1,
    hj.trans ((hp.joinedIn _ (mem_image_of_mem L hz) _ (mem_image_of_mem L ht')).mono hi)⟩
end Solve
theorem rise (h:Dock p) (hf:Label f p):
    ∃ X,0≤X ∧ X≤max 0 (ChamberWeakPath.bound p) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),Dock (curve p X t) ∧ Label f (curve p X t) ∧ ¬circuit (model (curve p X t)):=by
  obtain ⟨a,ha⟩:=Vale.pin h.mark
  obtain ⟨H⟩:=(Vale.point_trace h.mark).sectionFlow
  obtain ⟨s⟩:=h.solve ha H
  obtain ⟨X,hx,hh,d⟩:=h.choose hf
  exact ⟨X,hx,hh,((h.persists X).filter_mono nhdsWithin_le_nhds).and ((s.advance h ha d hf).and (d.no_loop X h))⟩
end Dock
end Chambers.Jetty