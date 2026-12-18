import CrowdInjectRise261
import CrowdPose261
/-! One component in the positive-degree, one-direction,
four-equilibrium sector with one occupied source nest of
two cycles and fixed orientation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {P : SecPair.Base} {c : ℝ} {f : Coeff}
namespace Inject
open SecPair.Base
theorem Rise.cover (h : Rise P c) (hf : Carry (next P c) f) : Socket f := by
  let T:=turn P c
  let F:=trip P c
  have hc : ContinuousOn F (Icc 0 T) := by
    intro t ht
    have hn : scale (slide P t) (c-t)≠0 := (scale_pos (h.frame ht) _).ne'
    apply ContinuousAt.continuousWithinAt
    unfold F trip next
    simp only [slide_a,slide_x,slide_u,slide_r]
    have hh : Continuous (fun t=>scale (slide P t) (c-t)) := by
      unfold scale; simp only [slide_x,slide_u];fun_prop
    unfold make;fun_prop (disch:=assumption)
  have hi : Carry (F 0) f := by rwa [show F 0=next P c from trip_begin ..]
  have hb := (carry_line isPreconnected_Icc hc (fun _ ht=>h.works ht)
    (left_mem_Icc.mpr h.ending.1.le) (right_mem_Icc.mpr h.ending.1.le)).mp hi
  apply hb.nonnegative
  change 0≤(trip P c (turn P c)).d
  rw [trip_d,h.goal,zero_div]
end Inject
theorem Carry.cover (h : Carry P f) : Socket f := by
  rcases le_or_gt 0 P.d with hd|hd
  · exact h.nonnegative hd
  obtain ⟨w,t,hb,hu⟩ := h
  obtain ⟨Q,c,x,hc,he,ht⟩ := Inject.extract w hb.valid
  subst P;subst t
  exact (Inject.launch x hc hb hd).cover ⟨w,_,hb,hu⟩

theorem Gaze.socket {s : Plane} {a b : ℝ} (h : Gaze a b f s) (hc : equalCounts (sizes f 0))
    (hd : (sizes f 0).2=2) : Socket f := by
  obtain ⟨P,t,k,A,w,ht,hk,hA,hg⟩ := SecPair.pose h
  have hj := joined_scale h.regular hk
  have hl := hj.trans (Affine.joined_change hA 0 hj.target_mem)
  rw [(change_spec A 0 _ hA.ne').unique hg] at hl
  have hh := (sizes_scale hk.ne' f 0).trans (hg.sizes_eq 0)
  rw [act_zero,add_zero] at hh
  have hv : sizes (w.path.F t) 0=sizes f 0 := hh.symm
  have hh : w.path.Ok t := CrowdPair.Route.ok_of_count ht
    ⟨hl.target_mem,by rwa [hv]⟩ (by rwa [hv])
  exact (show Carry P f from ⟨w,t,hh,hl⟩).cover

theorem double_row {x : SecWeak.Row} (hx : profile x=(1,1,2,1)) (cx : (sizes x 0).2=2) :
    Socket (reflect x) := by
  let f:=reflect x
  have hf : f∈U := (reflect_U _).mpr x.2.1
  have hr : Wheel.Rotor f := SecWeak.rotor_flip x.2.2.2.1.1 x.2.2.2.2.1
  have he : profile f=(1,1,2,1) := (SecWeak.profile_flip x).trans hx
  have ht : 0<tr f 0 := by simpa [f,flipY_zero] using ((zero_lt_one.trans_eq x.2.2.2.1.2.symm).trans_eq (reflect_tr x 0).symm)
  have hi := fun h : badInfinity f=>no_event hf (.inr (.inl h))
  obtain ⟨a,b,hd,hk⟩ := Node.has_Q (Node.Elliptic.delta_negative hi (congrArg Prod.fst he))
  have hz : sizes f 0=sizes x 0 := by simpa [flipY_zero] using (sizes_reflect x 0).symm
  simp only [profile,Zeros.counts,Prod.mk.injEq] at he
  have hrow : row f := ⟨he.1,he.2.1,by omega⟩
  obtain ⟨s,hs⟩ := ncard_eq_one.mp he.2.1
  have hs' : s∈Zeros.saddles f := by rw [hs];rfl
  have hm := occupied_iff.mpr (show (sizes f 0).2≠0 by rw [hz,cx];norm_num)
  have hv : 0<det f 0 := by linarith only [(occupied_focus hm).2,sq_nonneg (tr f 0)]
  have h : Gaze a b f s:=⟨⟨hi,hrow.degree hf,he.1,hd,hk⟩,hf,hs'.1,hs'.2,ht,hv,hr,hm⟩
  exact h.socket (by rw [hz];exact x.2.2.2.2.2.2) (by rwa [hz])

theorem double_same {x y : SecWeak.Row} (hx : profile x=(1,1,2,1)) (hy : profile y=(1,1,2,1))
    (cx : (sizes x 0).2=2) (cy : (sizes y 0).2=2) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  have hj := (double_row hx cx).same (double_row hy cy)
  apply SecWeak.row_component
  simpa [orient,reflect_twice] using orient_joined (false,true) hj
end Chambers.Fence.Crowd
