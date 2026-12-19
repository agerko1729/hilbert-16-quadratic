import CorkSun261
import RawLineClean261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
open Basin
variable {a:Sheet} {r d:ℝ}
def upside:Matrix2:=((-1,0),(0,-1))
theorem upright:0<determinant upside:=by simp [upside,determinant,wedge]
def beam (a:Sheet) (r:ℝ):=r-a.q*(m a+a.u)
def chip (a:Sheet) (r d:ℝ):RChart:=⟨a.q,-beam a r,a.C,(1+d)*(beam a r-r)+a.q*n a,
  a.q*n a*a.u-2*a.C*(1+d),a.C*(1+d)^2-a.q*n a*a.u*(1+d),0⟩
theorem lands (he:1+a.u*d=0):Pushes upside (0,1+d) (port a r d) (Perturb.coefficients (chip a r d).field):=by
  rw [←Sct.coeff]
  apply Binest.push_vel upright.ne'
  intro p;ext <;>simp [act,vel,hom,chip,upside,raw,Offset.Raw.make,port,reverse,reflect,seek,beam,C,m,he]
  · ring
  linear_combination p.2*he
theorem last (h:a.Side):1+a.u*duration a=0:=by unfold duration;field_simp [h.un.ne];ring
namespace Crew
variable (h:Crew a r)
include h
theorem aligned (hn:beam a r≠0) (ht:duration a<endAt a r):port a r (duration a)∈U:=by
  let d:=duration a
  have hv:=dur h.side
  have hp:=lands (r:=r) (last h.side)
  rw [←Sct.coeff] at hp
  have hc:=h.side.good
  apply h.walks ⟨hv,ht⟩
  apply Tests.Clean.no_neutral _ (h.only hv).around
  apply Tests.Clean.unpush hp
  apply Tests.line_clean rfl hc.1.1.ne' hc.1.2.ne (neg_ne_zero.mpr hn) hc.2.2.2.1.ne'
  · rw [hp.forward];exact (congrArg (act _) ((h.block ⟨hv.le,ht.le⟩).flip.rotor.base)).trans (act_zero _)
  rw [(hp.eigenvalues _).1];exact (h.trace ht).ne'
theorem occupied (hd:d∈Ico 0 (endAt a r)) (hu:port a r d∈U):(sizes (port a r d) 0).2≠0:=by
  have hz:vel (port a r d) 0=0:=(h.block (Ico_subset_Icc_self hd)).flip.rotor.base
  obtain ⟨G,hG,hs⟩:=(h.forced hd).self_of_nhds hz
  exact occupied_iff.mp ⟨G,Return.orbit_isolated (nonneutral hu) hG,(field_eval _ _).trans hz,hs⟩
theorem sunny (ht:duration a<endAt a r) (hj:JoinedIn U f (port a r (duration a)))
    (hs:Jump.Shoal.Two f) (ho:(field f).cycles.encard=1):Basin.sunny f:=by
  have hv:=dur h.side;have hc:=h.side.good
  exact Basin.align (lands (r:=r) (last h.side)) upright (add_pos one_pos hv) rfl hc.1.1 hc.1.2 hc.2.2.2.1
    hj (hs.along hj) ⟨(h.block ⟨hv.le,ht.le⟩).flip.rotor.base,h.trace ht⟩ (h.occupied ⟨hv.le,ht⟩ hj.target_mem) ho
end Crew
end Sheet.Bowing
end Chambers.Sct.Inlet
