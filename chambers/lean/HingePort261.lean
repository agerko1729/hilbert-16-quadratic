import HingeWeak261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
theorem frame_secant (hn:z≠m):∃M u,0<determinant M ∧ act M m+u=0 ∧ act M z+u=pole:=by
  let A:Matrix2:=(m-z,perp (m-z))
  have ha:0<determinant A:=by rw [show determinant A=Affine.sq (m-z) from wedge_perp _];exact Affine.sq_pos (sub_ne_zero.mpr hn.symm)
  have hx:act A pole=z-m:=by ext <;>simp [A,act,pole]
  refine ⟨inv A,-act (inv A) m,det_inv_pos ha,add_neg_cancel _,?_⟩
  rw [←sub_eq_add_neg,←act_sub,←hx,inv_act _ _ ha.ne']
theorem Patch.prepare (h:Patch f) (hf:f∈U):
    ∃g,JoinedIn U f g ∧ Land g ∧ 0<tr g 0 ∧ Pair g 0:=by
  obtain ⟨m,he,hs,hn⟩:=h
  obtain ⟨z,hz⟩:=hs.2.2.2
  have hd:0<det f m:=(FourCycles.good_det ((FourCycles.disk_marks _).subset_good (mark (hn.me he)))).trans_eq (field_det ..)
  obtain ⟨M,u,hM,hm,hz'⟩:=frame_secant (m:=m) (z:=z) (by rintro rfl;exact hz.2.1.not_ge hd.le)
  let g:=change M u f
  have ha:Pushes M u f g:=change_spec M u f hM.ne'
  have hj:=ha.joined hM hf
  have ht:=hs.push ha hM
  have hw:=hz.push ha hM
  have hv:2≤(sizes g 0).2:=by rw [←hm,←ha.sizes_eq];exact hn.me he
  rw [hm] at ht
  rw [hz'] at hw
  have hk:Guide g 0:=⟨ht,(FourCycles.disk_marks _).subset_good (mark hv)⟩
  exact ⟨g,hj,⟨ht.1,hk.axis hw.1,hw⟩,ht.2.1,hk.pair hj.target_mem hv⟩
theorem weak_suffices (h:WeakAll):Last.tally 2 1 3≤3:=by
  apply works
  intro f hp hf
  obtain ⟨g,hj,hl,ht,hs⟩:=hp.prepare hf
  exact (hl.close ht hs hj.target_mem h).prepend hj
theorem Weak.near (h:Weak f):∀ᶠg in 𝓝 f,Pinned g→tr g 0=0→Weak g:=by
  filter_upwards [h.1.near,h.2.2.stays h.1 h.2.1] with g hg hi he ht
  exact ⟨hg he,ht,hi he⟩
theorem Active.approach (h:Active f) (hr:∃ᶠg in 𝓝 f,Active g ∧ Reached g):Reached f:=by
  obtain ⟨a,ha⟩:=h.light
  obtain ⟨g,⟨hg,hj⟩,hh⟩:=(hr.and_eventually (h.same a)).exists
  exact ⟨a,ha,hj.yields ((hh hg).mpr ha)⟩
theorem transfer {X:Type*} [TopologicalSpace X] {S:Set X} (h:IsPreconnected S)
    {P:X→Coeff} (hc:ContinuousOn P S) (ht:∀x∈S,Active (P x)) {x y:X}
    (hx:x∈S) (hy:y∈S) (he:Reached (P x)):Reached (P y):=by
  obtain ⟨a,ha,hb⟩:=he
  exact ⟨a,connect h hc ht hx hy ha,hb⟩

end Chambers.Hinge
