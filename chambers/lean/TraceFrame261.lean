import TraceWall261
import AffinePath261

/-! Transport ordinary walls and their marked sectors
through affine maps and time reversals. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.TraceWall
open Chambers.Affine Wheel
variable {f g : Coeff} {p q u : Plane} {M : Matrix2} {d e : ℝ}

theorem Fair.push (h : Fair f) (hm : Pushes M u f g) : Fair g := by
  let N := inv M
  let v := -act N u
  have hn := hm.inverse.nonsingular
  have hc : Continuous (change N v) := change_cont continuous_const continuous_const continuous_id (fun _ => hn)
  have hs := hc.tendsto g
  rw [show change N v g=f from (change_spec N v g hn).unique hm.inverse] at hs
  filter_upwards [hs.eventually h] with k hk he
  have ha := change_spec N v k hn
  exact ha.regular.mp (hk fun hh => he (ha.inverse.finite hh))

theorem Fair.rev (h : Fair f) : Fair (-f) := by
  have hc := (continuous_neg : Continuous (fun k : Coeff => -k)).tendsto (-f)
  rw [neg_neg] at hc
  filter_upwards [hc.eventually h] with k hk he
  apply (neg_U k).mp (hk ?_)
  rintro ⟨p,hp,hh⟩
  rw [Node.neg_vel,neg_eq_zero] at hp
  rw [Node.neg_det,Node.neg_tr,neg_eq_zero] at hh
  exact he ⟨p,hp,hh⟩

theorem At.push (h : At f p d) (hm : Pushes M u f g) : At g (act M p+u) d :=
  ⟨(frame_zeros hm p).mpr h.zero,by rw [(hm.eigenvalues _).1];exact h.sign,
    by rw [(hm.eigenvalues _).2];exact h.pos,h.ne⟩
theorem At.rev (h : At f p d) : At (-f) p (-d) :=
  ⟨by rw [Node.neg_vel,h.zero,neg_zero],by rw [Node.neg_tr,neg_mul_neg];exact h.sign,
    by rw [Node.neg_det];exact h.pos,neg_ne_zero.mpr h.ne⟩

theorem Wall.push (h : Wall f p q d e) (hm : Pushes M u f g) :
    Wall g (act M p+u) (act M q+u) d e := by
  refine ⟨simple_push hm h.simple,fun hh => h.infinity (hm.inverse.infinity hh),h.fair.push hm,
    h.first.push hm,h.other.push hm,fun hh => h.distinct (hm.conjugacy.map.injective hh),?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := hm.conjugacy.map.surjective x
  change act M z+u ∈ zeros g ∧ 0<det g (act M z+u) ∧ tr g (act M z+u)=0 at hx
  rw [frame_zeros hm,(hm.eigenvalues z).1,(hm.eigenvalues z).2] at hx
  rcases h.weak z hx with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

theorem Wall.rev (h : Wall f p q d e) : Wall (-f) p q (-d) (-e) := by
  refine ⟨simple_rev h.simple,Node.neg_infinity h.infinity,h.fair.rev,h.first.rev,h.other.rev,h.distinct,?_⟩
  intro z hz
  apply h.weak
  simpa [TraceWall.weak,Node.neg_vel,Node.neg_tr,Node.neg_det] using hz
theorem Wall.swap (h : Wall f p q d e) : Wall f q p e d :=
  ⟨h.simple,h.infinity,h.fair,h.other,h.first,h.distinct.symm,fun z hz => (h.weak z hz).symm⟩

def frame (M : Matrix2) (u : Plane) (x : S) : S := (change M u x.1,act M x.2.1+u,act M x.2.2+u)

theorem Wall.path (h : Wall f p q d e) (hm : Pushes M u f g) (hd : 0 < determinant M) :
    JoinedIn (locus d e) (f,p,q) (g,act M p+u,act M q+u) := by
  let K : Set (Matrix2 × Plane) := directMatrices ×ˢ univ
  have hu : JoinedIn (univ : Set Plane) 0 u := by
    let L : ℝ → Plane := fun t => t • u
    have hl : Continuous L := by unfold L;fun_prop
    exact JoinedIn.ofLine hl.continuousOn (by simp [L]) (by simp [L]) (subset_univ _)
  have ht : JoinedIn K (Id2,0) (M,u) := (join_matrix hd).prod hu
  let F : Matrix2 × Plane → S := fun z => frame z.1 z.2 (f,p,q)
  have hc : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.prodMk
    · exact change_cont continuous_subtype_val.fst continuous_subtype_val.snd continuous_const
        (fun x : K => ne_of_gt x.2.1)
    change Continuous (fun x : K => (act x.val.1 p+x.val.2,act x.val.1 q+x.val.2))
    unfold act;fun_prop
  have hi : F '' K ⊆ locus d e := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.push (change_spec _ _ _ (ne_of_gt hx.1))
  have he : change M u f=g := (change_spec M u f hd.ne').unique hm
  simpa only [F,frame,change_id,act_id,add_zero,he] using (ht.map hc).mono hi

end Chambers.TraceWall
