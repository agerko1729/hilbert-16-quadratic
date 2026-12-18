import AscendRootsMap261
import AscendSector261
import AscendGeneric261

/-! Unconditional access for all clockwise source triples with
one real direction at infinity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane)
open Offset (Raw)
variable {f : Coeff} {m : Plane} {x : U}

theorem generic_reach {p : Raw} (hq : 0<p.q) (hk : p.q<1) (hgap : p.B^2+4*(1-p.q)*p.C<0)
    (hz : (p.make,m)∈fired) (hy : 0<m.2) (hj : JoinedIn U x.val (reflect p.make)) :
    ConnectedComponents.mk x∈Bautin.attached := by
  have hc : Continuous (fun b : ℝ => b^2+4*(1-p.q)*p.C) := by fun_prop
  obtain ⟨b,hb,hg,hs,ha⟩ := mixed_b hz (hc.continuousAt.eventually_mem (Iio_mem_nhds hgap))
  let t := adjust p m b
  have ht : 0<tr t.make m := by simpa using hs.1.2
  have hN := raw_positive (p:=t) hq hk hb (no_flat hs) hy ht.ne' hs.2.2
  exact raw_reach (p:=t) hq hk hg hN hs hy (hj.trans (reflected_path _ ha))

theorem one_reach (hz : (x.val,m)∈Lane) (ht : angularTag x.val=1) :
    ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨g,n,hg,hr,ha,hj⟩ := one_frame hz ht
  obtain ⟨hq,hC,hh⟩ := Trio.normal hr hj.target_mem (lane_high hg ha) ha
  have hk : g 3<1 := by
    by_contra! hn
    have hi := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (neg_nonneg.mpr hC.le)
    linarith only [sq_nonneg (g 4),hi,hh]
  let p := Tests.down (Binest.raw g)
  have hs : p.make=reflect g := by
    rw [←Binest.make_raw hr]
    funext i
    fin_cases i <;> simp [p,Tests.down,Binest.raw,Raw.make,reflect]
  have hf := lane_fired hg
  rw [←hs] at hf
  have hy : 0<(flipY n).2 := by
    have hw := hg.2.2.1
    change (jac g n).1.2<0 at hw
    rw [←Binest.make_raw hr] at hw
    simpa [jac,Raw.make,flipY] using hw
  have hgap : p.B^2+4*(1-p.q)*p.C<0 := by
    change (-g 4)^2+4*(1-g 3)*g 5<0
    linarith only [hh]
  apply generic_reach (p:=p) hq hk hgap hf hy
  rwa [hs,reflect_twice]

end Chambers.Ascend
