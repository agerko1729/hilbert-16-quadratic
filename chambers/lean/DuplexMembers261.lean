import DuplexDetune261

/-! Two distinct actual components in the same-source row, one
reached from each of the negative-first sign sectors. -/
open Set
noncomputable section
namespace Chambers.Twin.Branch
open Chambers.Affine
abbrev Row := sourceFields 1 equalCounts
variable {v k A m r u : ℝ}

def state (b : Bool) (x : Row) :=
  profile x=(1,2,2,0) ∧ sizes x 0=(1,1) ∧ (Color.shade (reflect x) ↔ b=true)
def ready (b : Bool) (x : Row) := ∃ (a : Pair) (e : ℝ) (z : Base),valid z ∧
    (0<z.2.2 ↔ b=true) ∧ JoinedIn U (reflect x) (a.form e) ∧
    JoinedIn target (a.ride 1 e) (place 1 1 z (roof z))

theorem Range.realize (w : Range A m r u) (hv : 0<v) (hk : 0<k) {b : Bool} (hr : 0<r ↔ b=true) :
    ∃ x,state b x ∧ ready b x := by
  let a := P v k A (r*u) (2*m+r) (u-A+2*m*r)
  have h : a.RailData := w.full hv hk
  have hA := zero_lt_one.trans w.width
  have hμ : 0<a.μ ↔ b=true := by
    change 0<k*(r*u)/A ↔ _
    rwa [div_pos_iff_of_pos_right hA,mul_pos_iff_of_pos_left hk,mul_pos_iff_of_pos_right (hA.trans w.scale)]
  have hd : -a.β=v*k*(2*m+r) := by simp [a,P]
  have he : a.form (-a.β)=wall v k A m r u := by rw [hd];rfl
  have hb : a.β<0 := neg_pos.mp (hd.symm ▸ mul_pos (mul_pos hv hk) w.other)
  have ha : angularTag (a.form (-a.β))=1 := by
    change (if 0<delta _ then 3 else 1)=1
    rw [he,ite_eq_right (w.neg hv hk).not_gt]
  obtain ⟨e,ht,hu,hN,hj⟩ := h.detune hb ha (he.symm ▸ w.first_neg hv hk)
  have hi : angularTag (a.form e)=1 := by simpa [angularTag,Pair.form] using ha
  have ho : occupied (a.form e) (1,0) := by rw [occupied_iff,hN];norm_num
  have hs : Suitable (false,true) (a.form e) (1,0) := by
    refine ⟨ho,?_,?_⟩
    · change 0<tr (reflect _) (flipY _)
      rw [reflect_tr];exact a.source ht (by norm_num)
    change 0<(jac (reflect (a.form e)) (flipY (1,0))).2.1
    simp [reflect,jac,Pair.form,flipY]
    linarith only [mul_pos h.good.1 (a.width h.good (i:=1) (by norm_num))]
  let x : Row := ⟨_,hs.value_mem hu (by simp [sigma,hi]) (by rw [hN];rfl)⟩
  have hjs : JoinedIn U (orient (false,true) (a.form e)) x.val :=
    center_joined ((orient_regular _ _).mpr hu) hs.time
  have hstep : JoinedIn U (reflect x) (a.form e) := by
    have hh := orient_joined (false,true) hjs.symm
    rw [orient_twice] at hh
    exact hh
  have hcomp := mk_eq_of_joined hstep.joined_subtype
  have hrow := (profile_eq hcomp).trans (h.row ht hu hi)
  change profile (reflect x)=(1,2,2,0) at hrow
  rw [SecWeak.profile_flip] at hrow
  have hsz : sizes x 0 = (1,1) :=
    (sizes_center hs.time).symm.trans ((sizes_orient _ _ _).trans hN)
  obtain ⟨G,hG⟩ := ho
  have hh := (Color.respects hcomp).trans ((h.color ht ⟨G,hG.1⟩).trans hμ)
  obtain ⟨z,hz,h'z,hpath⟩ := start_wall h hb ha (he.symm ▸ w.first_neg hv hk)
  exact ⟨x,⟨hrow,hsz,hh⟩,a,e,z,hz,h'z.trans hμ,hstep,hj.trans hpath⟩

theorem example_both (b : Bool) : ∃ x,state b x ∧ ready b x := by
  let z : Base := (1,1,if b then 1 else -1)
  have hz : valid z := by cases b <;> norm_num [z,valid]
  exact (ceiling hz).realize (v:=1) (k:=1) zero_lt_one zero_lt_one (by cases b <;> norm_num [z])

theorem separated {x y : Row} (hx : state true x) (hy : state false y) :
    ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  intro he
  let G : Row → U := fun z => ⟨reflect z,(reflect_U _).mpr z.2.1⟩
  have hg : Continuous G := (reflect_cont.comp continuous_subtype_val).subtype_mk _
  have hh := (Color.constant.comp_continuous hg).apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  change Color.shade (reflect x)=Color.shade (reflect y) at hh
  have : false=true := hy.2.2.mp (hh ▸ hx.2.2.mpr rfl)
  contradiction
end Chambers.Twin.Branch