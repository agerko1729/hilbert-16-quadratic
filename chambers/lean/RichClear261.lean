import RichTwin261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Twin Wheel Cut
variable {P:Base} {r:ℝ} {q:Plane}
theorem Box.last (h:Box P r) (hz:vel P.W q=0) (hd:0<det P.W q) (hn:q≠0) : tr P.W q<0 := by
  apply (h.reverse hz ?_).2
  intro hh
  rw [(axis_zero hz hh).resolve_left hn,show det P.W (1,0)= -P.a from (SecWeak.other ..).2.2] at hd
  exact hd.not_ge (neg_nonpos.mpr h.pos.le)
theorem Box.clean (h:Box P r) (he:∀K,¬Guard P.W K) : Hopf.Clean P.W 0 := by
  have hr:Rotor P.W:=SecWeak.rotor ..
  have hi:=h.outer.angle.1
  have hs:=h.outer.simple
  have hd:0<det P.W 0:=(seen P).det
  refine ⟨hr.base,hd,(SecWeak.origin ..).2.1,hs,hi,?_,?_,?_⟩
  · intro hc
    obtain ⟨N⟩:=network_of_circuit hc
    obtain ⟨q,K,hz,hf,hK,hh⟩:=anchored_network (N.interior hi (by rw [h.outer.angle.2.1];norm_num)) hs hi hr.base hd
    rcases eq_or_ne q 0 with rfl|hn
    · exact he _ (hK.guard hr hd)
    have hb : 0<det P.W q := by
      rw [Node.Focus,trace_jac,determinant_jac] at hf
      linarith only [hf,sq_nonneg (tr P.W q)]
    exact (h.vacant hz hb (h.last hz hb hn)).safe hf _ hK hh
  · intro z T hG
    have hu:=hG.projects
    obtain ⟨q,⟨hz,ht⟩,hb,_⟩:=FourCycles.periodic_orbit_mark hu
    rw [field_eval] at hz
    rw [field_trace,field_det] at ht
    rcases eq_or_ne q 0 with rfl|hn
    · exact he _ (periodic_guard hr hd hu hb)
    have hv:0<det P.W q := by linarith only [ht,sq_nonneg (tr P.W q)]
    exact (h.vacant hz hv (h.last hz hv hn)).none ⟨hz,hv,.inr ⟨_,hu,hb⟩⟩
  intro q hz ht hu
  by_contra hn
  exact (h.last hz ht hn).ne hu
theorem pool.caught (h:pool P) (hg:∃ᶠ t in 𝓝[>] (0:ℝ),FreeWall (advance P (-t))) : FreeWall P := by
  obtain ⟨r,hr⟩:=h
  refine ⟨hr.clean (excludes hr.localRim hr.time (L:=fun t=>advance P (-t)) (by simp [starts]) ?_ hg),hr.merit⟩
  simpa [advance,neg_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (E P)).const_add P
end Chambers.Sct.Rich