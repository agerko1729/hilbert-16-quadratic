import SpringSlopeRay261
import SpringBorder261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
theorem nearHit {w:Fleet f p m} (h:w.Hit z) (hw:w.Slide N) (hs:Family p M N) (hr:Ray p r):
    0≤z.2 ∧ 0≤side p r z:=by
  obtain ⟨b,hb,hc⟩:=hw
  have hk:∃ᶠu in 𝓝 ((0:ℝ),z),0<u.2.2 ∧ 0<side (slide p N u.1) r u.2:=by
    intro hn
    obtain ⟨U,hU,W,hW,hUW⟩:=mem_nhds_prod_iff.mp hn
    obtain ⟨i,⟨u,hu,hu'⟩,ht⟩:=((h W hW).and_eventually (hb.eventually hU)).exists
    have ha:Family (w.v i) M N:=by rw [hc];exact hs.moves _
    have hh:Ray (w.v i) r:=by rw [hc];exact hr.slides _ _
    have hd:Double (w.v i) (w.n i):=(w.haul i).1
    have he:=(w.red i).orbit
    have hm:=(hd.view.room ha).surround he
    apply hUW (a:=(b i,u)) ⟨ht,hu'⟩
    refine ⟨positive he hm hd.view.2.2.1 hd.1.pos hu,?_⟩
    rw [←hc];exact flank hh hd he hm hu
  have hc:Continuous (fun u:ℝ×Plane=>side (slide p N u.1) r u.2):=by unfold side slide beta;fun_prop
  have ha:0≤side (slide p N 0) r z:=Surge.belongs (x:=((0:ℝ),z)) (isClosed_le continuous_const hc)
    (hk.mono fun u hu=>hu.2.le)
  rw [begin] at ha
  exact ⟨Surge.belongs (x:=((0:ℝ),z)) (isClosed_le continuous_const continuous_snd.snd) (hk.mono fun u hu=>hu.1.le),ha⟩
theorem mark (h:Land f p M N m) (hr:Ray p r):0≤side p r m:=by
  have hc:Continuous (fun u:ℝ×Plane=>side (slide p N u.1) r u.2):=by unfold side slide beta;fun_prop
  have ha:0≤side (slide p N 0) r m:=Surge.belongs (x:=((0:ℝ),m)) (isClosed_le continuous_const hc)
    (h.here.mono fun u hu=>(first (hr.slides u.1 N) hu.1).le)
  rwa [begin] at ha
structure Hot (p:Raw) (r:ℝ) (z:Plane):Prop where
  zero:vel p.make z=0
  det:Chambers.det p.make z<0
  heat:0<tr p.make z
  y:0<z.2
  a:0≤side p r z
theorem escape (h:Land f p M N m) (hp:0<tr p.make m) (hr:Ray p r):∃z,Hot p r z:=by
  obtain ⟨w,hw⟩:=h.fleet
  obtain ⟨z,hz,hg⟩:=w.danger (h.room hp) (h.opened w hw hp)
  obtain ⟨hy,ha⟩:=nearHit hg hw h.family hr
  have hh:=hy.lt_of_ne (h.family.root hz.1).1.symm
  exact ⟨z,hz.1,hz.2.1,h.hot hp hz hh,hh,ha⟩
end Slope
end Chambers.Rock.Spring