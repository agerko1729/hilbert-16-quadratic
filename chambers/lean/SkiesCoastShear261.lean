import SkiesCoastAvoid261
import SkiesJetSink261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ)
variable {w:Data} {t:ℝ} (h:w.Roots)
include h
theorem drift (t:ℝ) (x:Plane):P (w.skew t) x=P w x+t*Q x:=by
  unfold P;rw [h.tilt,Tilt.move,SaddleForm.vel_left]
  simp [act,Tilt.matrix,h.transverse,Q]
def breeze (ht:0<t):Wind (w.skew t) w.f where
  dir:=true
  j:=t
  pos:=ht
  move x:=by
    rw [drift h];ext <;>simp [σ,P,Q,h.transverse]
def gale (ht:t<0):Wind (w.skew t) (-w.f) where
  dir:=false
  j:= -t
  pos:=neg_pos.mpr ht
  move x:=by
    rw [Node.neg_vel,drift h];ext <;>simp [σ,P,Q,h.transverse]
theorem sink_avoids (hu:test w<0) (ht:rate w<t) (hF:Turns (atRate w t))
    (hg:w.f∈U) (hn:(sizes w.f w.q).2=1) (hs:tr w.f w.q<0):¬circuit (atRate w t).f:=
  (breeze h (sub_pos.mpr ht)).avoids (at_roots h t) hu hF ⟨hs,nonneutral hg,hn⟩
theorem source_avoids (hu:test w<0) (ht:t<rate w) (hF:Turns (atRate w t))
    (hg:w.f∈U) (hn:(sizes w.f w.q).2=1) (hs:0<tr w.f w.q):¬circuit (atRate w t).f:=by
  apply (gale h (sub_neg.mpr ht)).avoids (at_roots h t) hu hF
  rw [sizes_neg] at hn
  exact ⟨by rw [Node.neg_tr];exact neg_neg_of_pos hs,nonneutral ((neg_U _).mpr hg),hn⟩
end Chambers.Skies.Median.Coast