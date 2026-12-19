import CrestResolve261
import SaddleFrames261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Corners
open Chambers.Affine
variable {f:Coeff} {m z:Plane} {G:Set Plane}

open SaddleForm (matrix)
theorem split (f:Coeff) (m z:Plane):
    2*(det f m+det f z)=4*det f ((1/2:ℝ) • (z+m))+determinant (matrix f (z-m) 0):=by
  simp [det,determinant,wedge,SaddleForm.matrix];ring
theorem defect (hf:leadingTag f= -2) (hm:vel f m=0) (hz:vel f z=0) (hn:z≠m):
    det f z+det f m<0:=by
  have hh:=Crest.Transfer.mean hm z
  have hd:=SaddleForm.neg_iff f |>.mp hf (z-m) (sub_ne_zero.mpr hn)
  have ht:det f ((1/2:ℝ) • (z+m))=0:=by
    rw [←determinant_jac]
    by_contra he
    apply SaddleForm.nonzero_act he (sub_ne_zero.mpr hn)
    exact hh.symm.trans hz
  linarith only [hd,ht,split f m z]

structure Room (f:Coeff) (m:Plane):Prop where
  low:leadingTag f= -2
  zero:vel f m=0
  det:0<det f m
namespace Room
variable (h:Room f m)
include h
theorem others (hz:vel f z=0) (hn:z≠m):Chambers.det f z<0:=by
  linarith only [defect h.low h.zero hz hn,h.det]
theorem unique (hz:vel f z=0) (hn:0≤Chambers.det f z):z=m:=by
  by_contra hi;exact (h.others hz hi).not_ge hn
theorem simple:SimpleZeros f:=by
  intro x hx;rcases eq_or_ne x m with rfl|hh
  · exact h.det.ne'
  exact (h.others hx hh).ne
theorem inf:¬badInfinity f:=SaddleForm.infinity_good h.low
theorem source (ht:0<tr f m):Node.Source f m:=⟨h.zero,h.det,ht,fun _ he hn=>h.others he hn⟩
open FourCycles FourCycles.Saddle FourCycles.Confinement FourCycles.One.Stable in
theorem surround (hg:(field f).PeriodicOrbit G):FourCycles.Surrounds G m:=by
  obtain ⟨w,hw,hn,⟨T,hT,ht⟩,rfl⟩:=hg
  obtain ⟨z,hz,hs⟩:=(show FourCycles.Loop (field f) from ⟨w,hw,hn,T,hT,ht⟩).encloses
  have hd:0<Chambers.det f z:=(FourCycles.good_det (FourCycles.enclosed_good hs hz)).trans_eq (field_det ..)
  exact h.unique ((field_eval ..).symm.trans hz) hd.le ▸ hs
end Room
end Chambers.Corners