import JettySlide261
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

def Way (p:Params) (X:ℝ):Prop:=¬circuit (model p) ∨ (0<Trident.G p ∧
    ∃ k:Sct.Jump.Knot (code p),∃ P:Panel (code p) k,Downhill (p:=p) X P.gap)
theorem choose (h:Dock p) (hf:Label f p):
    ∃ X,0≤X ∧ X≤max 0 (ChamberWeakPath.bound p) ∧ Way p X:=by
  by_cases he:circuit (model p)
  · have hg:=h.positive hf he
    obtain ⟨x,hx,k,P,hd⟩:=tilted (v:=code p) h.toWall h.sound hg h.mark.weak.le he
    exact ⟨x,hx.1.le,hx.2.le.trans (le_max_right ..),.inr ⟨hg,k,P,hd⟩⟩
  exact ⟨0,le_rfl,le_max_left ..,.inl he⟩
theorem Way.no_loop (d:Way p X) (h:Dock p):∀ᶠ t in 𝓝[>] (0:ℝ),¬circuit (model (curve p X t)):=by
  have ht:=h.toward X
  suffices hh:∀ᶠ t:ℝ in 𝓝 0,0<t → ¬circuit (model (curve p X t)) by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he hu
    exact he hu
  rcases d with he|⟨hg,k,P,hd⟩
  · exact (ht.eventually (h.open_no_loop he)).mono fun _ he _=>he
  have he:P.gap (code (curve p X 0))=0:=by rw [ChamberWeakPath.at_zero h.toWall,P.zero]
  have hs:=eventually_nhdsWithin_sign_eq_of_deriv_neg hd he
  have hz:∀ᶠ v in 𝓝 (code p),0<Trident.G (decode v):=
    (Trident.cont_data h.mark.toArea h.dn 0).1.eventually_const_lt hg
  filter_upwards [hs,ht.eventually hz,ht.eventually P.rails,h.persists X] with t hs hg hr hw hu hn
  have he:=detects P hr hw.sound hw.mark.weak.le hg hn
  exact (sign_eq_neg_one_iff.mp (hs.trans (sign_neg (sub_neg.mpr hu)))).ne he
namespace Solve
variable (s:Solve a H) {X}
include h ha
theorem regular (d:Way p X) (hf:Label f p):
    ∀ᶠ z:Key×ℝ in 𝓝 (point p,0),s.Good f z.1 → 0<z.2 → F (s.go X z)∈U:=by
  have hu:=flows (p:=p) X
  have ht:Tendsto (s.go X) (𝓝 (point p,0)) (𝓝 (code p)):=(s.upto h).comp hu
  have hp:=hu.eventually (s.ready h ha)
  rcases d with he|⟨hg,k,P,hd⟩
  · filter_upwards [hp,ht.eventually (h.open_no_loop he)] with z hp he hw _
    obtain ⟨_,hv,L,J,C⟩:=hp.2.2 (stays X _ _ hw.1)
    exact C.regular hv he
  have hz:∀ᶠ v in 𝓝 (code p),0<Trident.G (decode v):=
    (Trident.cont_data h.mark.toArea h.dn 0).1.eventually_const_lt hg
  have hh:∀ᶠ w in 𝓝 (point p),s.Good f w→P.gap (s.map w)≤0:=by
    filter_upwards [(s.peek h ha).eventually (h.inward hf P),s.shooting h ha] with w he hw hp
    exact he ⟨hw hp.1,hp.2⟩
  filter_upwards [hp,ht.eventually hz,ht.eventually P.rails,s.descends h ha X P.analytic hd,
    continuousAt_fst.eventually hh] with z hp hg hr hd he hw hT
  obtain ⟨_,hv,L,J,C⟩:=hp.2.2 (stays X _ _ hw.1)
  exact clear P hr C hv hg ((hd hT).trans_le (he hw)).ne
end Solve
end Dock
end Chambers.Jetty