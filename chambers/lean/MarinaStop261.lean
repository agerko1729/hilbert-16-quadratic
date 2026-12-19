import MarinaReach261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open Wheel
structure Beach (f:Coeff) (q B C:ℝ) (L:Matrix2):Prop where
  close:L∈closure (mates f q B C)
  room:Corners.Room (poly q B C L) 0
  spin:Rotor (poly q B C L)
  past:Comes (poly q B C L)
  event:trace L=0 ∨ (0<trace L ∧ neutral (poly q B C L))
theorem Beach.noloop (h:Beach f q B C L):¬circuit (poly q B C L):=h.past.noloop h.room h.spin
theorem Beach.robust (h:Beach f q B C L) (ht:0<trace L):Tests.Robust (poly q B C L) 0:=
  h.past.robust h.room (trace_zero.symm ▸ ht)
theorem Ship.index (h:Ship f):0<det f 0:=by
  nlinarith only [(occupied_focus (occupied_iff.mpr (h.count.trans_ne one_ne_zero))).2,sq_nonneg (tr f 0)]
theorem Beach.of (hz:L∈closure (mates f q B C)) (h:Corners.Room (poly q B C L) 0)
    (he:Comes (poly q B C L)) (hh:¬Ship (poly q B C L)):Beach f q B C L:=by
  have ht:Continuous (trace:Matrix2→ℝ):=by unfold trace;fun_prop
  have hp:0≤trace L:=closure_minimal (fun A (hr:A∈mates f q B C)=>by
    change 0≤trace A
    exact trace_zero ▸ hr.1.trace.le) (isClosed_le continuous_const ht) hz
  rcases hp.eq_or_lt with hp|hp
  · have h₀:Node.Focus L:=by rw [Node.Focus,←hp];nlinarith only [show 0<determinant L from det_zero ▸ h.det]
    have hi:0≤L.1.2:=closure_minimal (fun A (hr:A∈mates f q B C)=>by
      simpa [initial,jac_zero,act,wedge] using (hr.1.spin.rot (1,0) (by simp)).le)
      (isClosed_le continuous_const (continuous_fst.snd:Continuous (fun A:Matrix2=>A.1.2))) hz
    exact ⟨hz,h,⟨zero,fun p hn=>by
      rw [initial,jac_zero];exact pos_of_mul_pos_right (h₀.sign hn) hi⟩,he,.inl hp.symm⟩
  have hv:0<tr (poly q B C L) 0:=trace_zero.symm ▸ hp
  have hr:=he.advance h hv
  refine ⟨hz,h,hr,he,.inr ⟨hp,?_⟩⟩
  by_contra hn
  have hu:(poly q B C L)∈U:=(regular_iff _).mpr (by
    rintro (a|a|a|a)
    · exact h.nobad hv.ne' a
    · exact h.inf a
    · exact hn a
    exact he.noloop h hr a)
  apply hh
  refine ⟨hu,hv,hr,?_⟩
  have hc:Continuous (fun A:Matrix2=>(poly q B C A,(0:Plane))):=cont_poly.prodMk continuous_const
  obtain ⟨A,ha,hb⟩:=((mem_closure_iff_frequently.mp hz).and_eventually
     ((hc.tendsto L).eventually ((Capture.upper _ hu).mark hu zero))).exists
  exact (congrArg Prod.snd (hb zero)).symm.trans ha.1.count
theorem Run.stop (h:Run q B C L t) (hq:q<0) (hc:0<C) (he:JoinedIn U f (poly q B C L)):
    Beach f q B C (drift q B C L t):=by
  have hb:=h.before 0 ⟨le_rfl,h.pos⟩
  rw [begin] at hb
  have hd:0<determinant L:=det_zero ▸ hb.index
  exact Beach.of (h.approach he) (inside hq hc ((d_drift (mul_neg_of_neg_of_pos hq hc)).symm ▸ hd))
    (h.comes hq hc) h.edge

end Chambers.Rock.Marina
