import SingleLocal261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.AlignMark
open Chambers.Affine Wheel
variable {f g : Coeff} {p n u : Plane} {M : Matrix2}
def Backward (f : Coeff) (p : Plane) := Forward (-f) p
theorem backwards {p : Plane} (h : ∀v:Plane,v≠0 → ang f v=0 → turn f p v<0) : Backward f p := by
  intro v hn he
  have ht : ang (-f) v= -ang f v := by simp [ang,hom];ring
  have hv : turn (-f) p v= -turn f p v := by simp [turn,jac,act,wedge];ring
  rw [ht,neg_eq_zero] at he
  rw [hv]; exact neg_pos.mpr (h v hn he)
theorem Backward.near (h : Backward f p) : ∀ᶠ w : Coeff × Plane in 𝓝 (f,p),Backward w.1 w.2 :=
  ((continuous_fst.neg.prodMk continuous_snd).tendsto (f,p)).eventually (Forward.near h)
theorem Backward.push (h : Backward f p) (hv : Pushes M u f g) (he : 0<determinant M) :
    Backward g (act M p+u) := by
  have hn : Pushes M u (-f) (-g) := by
    refine ⟨hv.nonsingular,?_⟩
    intro z
    have hm := hv.action z
    have he := congrArg Prod.fst hm
    have hf := congrArg Prod.snd hm
    ext <;> simp [pairH,hom,act] at he hf ⊢ <;> linarith only [he,hf]
  exact Forward.push h hn he
theorem Backward.lower {r : Offset.Raw} (h : Backward r.make p) : p.2<0 := by
  have hp := h (1,0) (by simp) (by simp [ang,hom,Offset.Raw.make])
  simpa [turn,jac,wedge,act,Offset.Raw.make] using hp
def descends (f : Coeff) (m : Plane) := ∀p,vel f p=0 → p≠m → tr f p<0 ∨ Backward f p
theorem descends.push (h : descends f p) (hv : Pushes M u f g) (he : 0<determinant M) :
    descends g (act M p+u) := by
  intro a ha hn
  obtain ⟨n,rfl⟩ := surj_frame hv a
  rw [(hv.eigenvalues n).1]
  exact (h n ((frame_zeros hv _).mp ha) (fun e => hn (by rw [e]))).imp_right (fun h => h.push hv he)
theorem descends.stays (h : descends f 0) (hs : SimpleZeros f) (h₀ : vel f 0=0) (hi : ¬badInfinity f) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → descends g 0 := by
  have hl := leading_of_good_infinity hi
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ 0 → tr g (b p g)<0 ∨ Backward g (b p g) := by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    by_cases he : p=0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    rcases h p hp he with ht|ht
    · exact (hc.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const ht)).mono fun _ h _ => .inl h
    exact (hc.eventually ht.near).mono fun _ h _ => .inr h
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb 0 h₀).unique] with g hh hb he hg p hp hn
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  exact hh q hq (by rintro rfl;exact hn (he hg))



end Chambers.AlignMark
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel AlignMark
variable {f : Coeff}
theorem Usable.confined (h : Usable f) (hs : vel f 0=0) (ht : 0<tr f 0)
    (ha : Forward f 0) (hf : descends f 0) : noPair f := by
  by_contra hp
  have he : Tests.Robust f 0 := by
    intro G _ _ hh
    exact (hp (fun H hH J hJ => (hh _ hH.1 hH.2).symm.trans (hh _ hJ.1 hJ.2))).elim
  have hc := h.clean_at hs ht.ne' he
  obtain ⟨A,u,g,hA,hg,hrect,hq,hgap,hpol,hlog,hmix⟩ := h
  let p := Binest.raw g
  have hj : p.make=g := Binest.make_raw hrect
  have hm : Pushes A u f p.make := by rw [hj];exact hg
  have hy : Tests.Strong p := ⟨hq,hgap,hlog,by change 1+2*g 3≠0;intro h;apply hpol;linarith only [h],hmix⟩
  have hx := hy.local_upper ((frame_zeros hm _).mpr hs) (ha.push hm hA).upper
    (((hm.eigenvalues 0).1.trans_ne ht.ne')) (by
      intro a hz hv hn
      obtain ⟨q,rfl⟩ := surj_frame hm a
      rw [(hm.eigenvalues q).1,(hm.eigenvalues 0).1]
      rcases hf q ((frame_zeros hm _).mp hz) (fun h => hn (by rw [h])) with he|he
      · exact mul_neg_of_neg_of_pos he ht
      exact ((he.push hm hA).lower.not_gt hv).elim)
  have hu := Tests.Narrow.unpush hm hx
  apply hp
  intro G hG H hH
  have hz := (field_eval _ _).trans hs
  exact hu (hc.belongs hz hG.1 hG.2) (hc.belongs hz hH.1 hH.2)


theorem descends_test (h : descends f 0) (ha : Forward f 0) (hs : SimpleZeros f) (h₀ : vel f 0=0)
    (hi : ¬badInfinity f) : Testable f := by
  have ht : Tendsto (fun g:Coeff => (g,(0:Plane))) (𝓝 f) (𝓝 (f,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.stays hs h₀ hi,ht.eventually ha.near] with g hg ha hp hu
  exact hu.confined hp.1 hp.2 ha (hg hp.1)
end Chambers.Node.Elliptic