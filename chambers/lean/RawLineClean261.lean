import LineClean261
import TestRaw261

/-! A zero constant term in the vertical equation needs no generic
    approximation. The horizontal line then remains invariant. -/
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
open FourCycles (DoubleParams Loop)
variable {p : Raw} {m : Plane}

theorem line_clean (hg : p.g=0) (hq : p.q≠0) (hq' : p.q≠1) (hB : p.B≠0) (hC : p.C≠0)
    (hm : vel p.make m=0) (ht : tr p.make m≠0) : Clean (field p.make) m := by
  by_cases hd : p.d=0
  · rw [spec]
    intro G _ P x hP
    obtain ⟨z,hz,hn,⟨T,hT,hper⟩,_⟩ := hP.1
    let L : Loop (chart p).field := ⟨z,hz,hn,T,hT,hper⟩
    obtain ⟨s,hs⟩ := FourCycles.Perko.Chart.damping_zero L
    have hh : (L.z s).2≠0 := by
      rcases FourCycles.Perko.Chart.half_plane L with h|h
      · exact (h s).ne'
      exact (h s).ne
    change p.d+p.B*(L.z s).2 - (1+2*p.q)*p.g/(L.z s).2=0 at hs
    rw [hd,hg,zero_add,mul_zero,zero_div,sub_zero] at hs
    exact (mul_ne_zero hB hh hs).elim
  have hxy : Line.xy p.make := ⟨hg,rfl,rfl,rfl,rfl,rfl⟩
  let s := (p.make 1)⁻¹
  have hs : s≠0 := inv_ne_zero hd
  have h := hxy.normal hd hB
  let n := act (Line.linear p.make) m + 0
  have hm' : vel (Line.target p.make) n=0 := by
    rw [h.forward,vel,smul_hom,←vel,hm,smul_zero,act_zero]
  have ht' : tr (Line.target p.make) n≠0 := by
    rw [(h.eigenvalues m).1,smul_tr]
    exact mul_ne_zero hs ht
  let v : DoubleParams := ⟨p.q,p.C/p.B^2,0,-p.e/(p.d*p.B),p.j/p.d^2⟩
  have hv : field (Line.target p.make)=v.field := Line.form_field _ _ _ _
  have hc : Line.Shape v := ⟨rfl,hq,sub_ne_zero.mpr hq'.symm,div_ne_zero hC (pow_ne_zero _ hB)⟩
  apply Clean.unscale hs
  apply Clean.unpush h
  rw [←field_eval,hv] at hm'
  rw [←field_trace,hv] at ht'
  rw [hv]
  exact hc.clean hm' ht'

end Chambers.Tests
