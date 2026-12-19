import PorticoSummit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Chambers.Lift (up up_affine affine_up)
variable {N:Network f} {u:Data}
lemma hemmed (hi : N.Interior) {q : Space} (hq : q ∈ N.support) :
    ∃ K, Carrier f K ∧ affine q ∈ K ∧ K ⊆ affine '' N.support := by
  rcases hq with hq|⟨a,b,z,hz,t,rfl⟩
  · obtain ⟨K,hK,h⟩ := confined_passage hi (N.go q hq q hq)
    exact ⟨K,⟨h.size,h.knots,h.arc,h.returns⟩,h.left,hK⟩
  obtain ⟨S,hS,hP⟩ := confined_passage hi (N.go _ hz.right _ hz.left)
  have h := (arc_passage hi hz).thenPassage hP
  refine ⟨_,⟨h.size,h.knots,h.arc,h.returns⟩,.inl (.inr (.inr ⟨t,rfl⟩)),union_subset ?_ hS⟩
  rintro _ (rfl|rfl|⟨u,rfl⟩)
  · exact ⟨_,N.knot_mem hz.left,rfl⟩
  · exact ⟨_,N.knot_mem hz.right,rfl⟩
  exact ⟨_,N.track_mem hz u,rfl⟩

lemma hugged {N : Network f} (hi : N.Interior) (hf : SimpleZeros f)
    (hb : ¬badInfinity f) (hp : vel f p = 0) (hd : 0 < det f p) :
    ∃ p K, vel f p = 0 ∧ Node.Focus (jac f p) ∧ Anchored f p K ∧ K ⊆ affine '' N.support := by
  have C := N.chart hi
  by_contra hn
  have hc : N.Cuts f affine := by
    intro a ha hs
    have hpos : 0 < det f a := lt_of_le_of_ne hs fun he => hf _ ha he.symm
    by_cases hfocus : Node.Focus (jac f a)
    · obtain ⟨v,hv,hv'⟩ := has_root f
      refine ⟨v,C.strict_line a v ?_⟩
      intro q hq he
      obtain ⟨K,hK,hm,hs⟩ := hemmed hi hq
      exact (hn ⟨a,K,ha,hfocus,⟨hK,_,hm,line_ang hv hv' he⟩,hs⟩).elim
    rw [Node.Focus,trace_jac,determinant_jac,not_lt] at hfocus
    have ht : tr f a ≠ 0 := by intro e; rw [e] at hfocus; linarith
    have hv : Collar.Permitted f a := hfocus.lt_or_eq.imp_right (Collar.repeated hb hpos)
    rcases hv.dichotomy hpos ht with ⟨v,hv,hr,hh⟩|⟨v,hv⟩
    · refine ⟨v,C.invariant_line ha hpos hv ?_⟩
      intro t
      rw [Collar.sweep ha,hr,hh,mul_zero,mul_zero,add_zero]
    exact ⟨v,C.strict_line a v fun _ hq he => hv.cross ha hpos (C.outer ha hpos hq) he⟩
  exact hc.impossible C hp hd


def travelling (f:Coeff) (x:Space):=∃z,Limit.connection f z ∧ z 0=x
lemma enroute {z:ℝ→Space} (h:Limit.connection f z) (t:ℝ):travelling f (z t):=⟨_,h.shift t,by simp⟩
lemma support {w:Space} (h:w∈N.support):∃ᶠx in 𝓝 w,travelling f x:=by
  rcases h with h|⟨a,b,z,h,t,rfl⟩
  · obtain ⟨b,z,h⟩:=N.leaves h
    exact h.start.frequently (Eventually.of_forall (enroute ⟨N,_,_,h⟩)).frequently
  exact fun hh=>hh.self_of_nhds (enroute ⟨N,a,b,h⟩ t)
lemma isolated (h:Angle.focus f (up p)):∀ᶠx:Coeff×Space in 𝓝 (f,up p),¬travelling x.1 x.2:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩:=hh.choice
  have hf:Tendsto Prod.fst (l:Filter (Coeff×Space)) (𝓝 f):=(continuous_fst.tendsto _).mono_left hl
  obtain ⟨a,ha,he⟩:=Solution.extract (hz.mono fun _ h=>h.1.trajectory.solution) hf
  have ht:Tendsto (fun v=>z v 0) (l:Filter (Coeff×Space)) (𝓝 (up p)):=
    ((continuous_snd.tendsto _).mono_left hl).congr' (hz.mono fun _ h=>h.2.symm)
  have hk:a 0=up p:=tendsto_nhds_unique (he 0) ht
  have hd:Tendsto a atTop (𝓝 (up p)):=by
    rw [ha.const_of_zero (s:=0) (hk.symm ▸ h.1.2),hk];exact tendsto_const_nhds
  exact Limit.track_nonfocal hf ⟨z,hz.mono fun _ h=>h.1,he⟩ hd h
lemma fenced (h:Data.Tower u):∃r> (0:ℝ),∀ᶠg in 𝓝 (Data.model u),∀ (N:Network g),N.Interior→∀p∈affine '' N.support,r<‖p‖:=by
  have he:Limit.weak (Data.model u) (up 0):=by
    refine ⟨⟨Chambers.Lift.up_disk _,Sct.Jump.Shoal.Keel.fixed_up Data.zero⟩,?_,?_⟩
    · rw [Chambers.Lift.height];exact inv_pos.mpr (Chambers.Lift.speed_pos _)
    rw [affine_up];exact ⟨(Data.home h.base).det,Data.trace⟩
  have ht:Continuous (fun x:Coeff×Plane=>(x.1,up x.2)):=continuous_fst.prodMk (Chambers.Lift.continuous_up.comp continuous_snd)
  have hh:∀ᶠx:Coeff×Plane in 𝓝 (Data.model u,0),∀N:Network x.1,N.Interior→x.2∉affine '' N.support:=by
    filter_upwards [(ht.tendsto (Data.model u,0)).eventually (eventually_eventually_nhds.mpr (isolated he.focus))] with x hi N hn
    rintro ⟨a,ha,hx⟩
    have hk:up x.2=a:=hx ▸ up_affine (N.disk_mem ha) (hn _ ha)
    rw [hk] at hi
    exact support ha ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hi)
  rw [nhds_prod_eq] at hh
  obtain ⟨P,hP,Q,hQ,h⟩:=eventually_prod_iff.mp hh
  obtain ⟨r,hr,hq⟩:=Metric.mem_nhds_iff.mp hQ
  refine ⟨r/2,half_pos hr,hP.mono fun _ hg N hi p hp=>lt_of_not_ge fun he=>h hg (hq ?_) N hi hp⟩
  simpa only [Metric.mem_ball,dist_zero_right] using he.trans_lt (half_lt_self hr)
end Hill
end Chambers.Portico
