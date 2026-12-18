import TrioData261

/-! Horizontal alignment and extraction of the nodal parameters. -/
open Set
noncomputable section
namespace Chambers.Trio
open Chambers.Affine Chart Wheel AlignTrio
variable {f g : Coeff} {p q r : Plane}

theorem horizontal (hf : f ∈ U) (hl : leadingTag f = 2) (hp : Correct f p q) (hz : ang f (q-p) = 0) :
    ∃ g p q, JoinedIn U f g ∧ Rect g ∧ Correct g p q ∧ p.2 = q.2 := by
  let M := rotate (q-p)
  let g := change M 0 f
  have hn := sub_ne_zero.mpr hp.ne
  have hm := rotate_pos hn
  have he : Pushes M 0 f g := change_spec _ _ _ hm.ne'
  have hh : g 9 = 0 := rotate_spec hn hz
  have hu : g ∈ U := he.regular.mpr hf
  have ht : leadingTag g = 2 := (linear_regular_tag hf hm 0).2.symm.trans hl
  have hs : g 10 ≠ 0 := by
    have h := Binary.definite_iff.mp ht 1 0 (.inl one_ne_zero)
    intro h₀; simp [Binary.halfJac,hh,h₀] at h
  let v := offset g
  let N := shear g
  let l := process g
  have hn' : 0 < determinant N := shear_direct hs
  have ha : Pushes N v g l := change_spec _ _ _ hn'.ne'
  have hb := he.comp ha
  let T := fun p => act (compose N M) p + (act N 0+v)
  refine ⟨l,T p,T q,(he.joined hm hf).trans (ha.joined hn' hu),processed hs hh,?_,?_⟩
  · exact ⟨Twin.source_push hp.1 hb,
      ⟨(frame_zeros hb _).2 hp.2.1,(hb.eigenvalues q).2.symm ▸ hp.2.2.1,
        (hb.eigenvalues q).1.symm ▸ hp.2.2.2⟩⟩
  simp [T,N,M,shear,compose,act,rotate]; ring

theorem normal (h : Rect f) (hf : f ∈ U) (hl : leadingTag f = 2) (ha : angularTag f = 1) :
    0 < f 3 ∧ f 5 < 0 ∧ (f 4)^2 < 4*(1-f 3)*(-f 5) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hk := Binary.definite_iff.mp hl 1 0 (.inl one_ne_zero)
  have hc := Binary.definite_iff.mp hl 0 1 (.inr one_ne_zero)
  simp [Binary.halfJac,h3,h4,h5] at hk hc
  have hd := delta_neg (fun he => no_event hf (.inr (.inl he))) ha
  rw [horizontal_delta h3] at hd
  have he := neg_of_mul_neg_right hd (sq_nonneg _)
  simp [disc,beta,kappa,h4,h5] at he
  exact ⟨hk,hc,by linarith only [he]⟩

theorem axes (h : Rect f) (hk : 0 < f 3) (hp : Correct f p q) (hy : p.2 = q.2) :
    p.2 = 0 ∧ q.2 = 0 ∧ f 6 = 0 ∧ f 0 < 0 := by
  have hn : q.1 ≠ p.1 := fun he => hp.ne (Prod.ext he hy.symm)
  have hv := h.xy hp.1.1
  have hu := h.xy hp.2.1
  have hp' : p.2 = 0 := by
    rw [←hy] at hu
    apply (mul_eq_zero.mp (show (q.1-p.1)*p.2 = 0 by linarith only [hu,hv])).resolve_left
    exact sub_ne_zero.mpr hn
  have hq' := hy.symm.trans hp'
  have ha : f 6 = 0 := by rw [hp'] at hv; linarith only [hv]
  have hx (r : Plane) (hr : r ∈ Chart.marks f) (hy : r.2 = 0) : 0 < r.1*tr f r := by
    apply h.on_axis ha hr
    intro hz
    have hd := hr.2
    simp [det,h.1,h.2.1,hz,hy] at hd
  have hx' := pos_of_mul_pos_left (hx p ⟨hp.1.1,hp.1.2.1⟩ hp') hp.1.2.2.le
  have hx'' := neg_of_mul_pos_left (hx q ⟨hp.2.1,hp.2.2.1⟩ hq') hp.2.2.2.le
  have h0 := congrArg Prod.fst hp.1.1
  have h1 := congrArg Prod.fst hp.2.1
  simp [vel,hom,hp',hq'] at h0 h1
  have he : f 0 = f 3*p.1*q.1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination q.1*h0 - p.1*h1
  exact ⟨hp',hq',ha,he.symm ▸ mul_neg_of_pos_of_neg (mul_pos hk hx') hx''⟩

theorem extract (hf : f ∈ U) (hr : profile f = (1,1,2,1)) (h : Rect f)
    (hp : Correct f p q) (hy : p.2 = q.2) :
    ∃ z : Data, ∃ d, z.Good ∧ 0 < d+z.b ∧ f = z.F d := by
  have hidx := (Zeros.profile_index hf).2
  simp only [profile,Zeros.counts,Prod.mk.injEq] at hr
  obtain ⟨hk,hc,hB⟩ := normal h hf (by omega) hr.1
  obtain ⟨hp',hq',ha,h0⟩ := axes h hk hp hy
  have hs : ∃ r ∈ Zeros.sources f, r ≠ p := by
    by_contra! hn
    have he := ncard_le_ncard (show Zeros.sources f ⊆ {p} from hn)
    rw [ncard_singleton] at he; omega
  obtain ⟨r,hs,hn⟩ := hs
  have hs' : r.2 ≠ 0 := by
    rw [←hp']; exact same_y h ⟨hp.1.1,hp.1.2.1⟩ ⟨hs.1,hs.2.1⟩ hn (mul_pos hp.1.2.2 hs.2.2)
  have hx : r.1 = 0 := (mul_eq_zero.mp (by simpa [ha] using h.xy hs.1)).resolve_right hs'
  have hD := hs.2.1
  have he := congrArg Prod.fst hs.1
  have ht := hs.2.2
  rw [h.trace,hx] at ht
  obtain ⟨h7,h8,h9,h10,h11⟩ := h
  simp [vel,hom,hx] at he
  simp [det,h7,h8,h9,h10,h11,hx] at hD
  let z : Data := ⟨f 3,-f 0,f 4*r.2,-f 5*r.2^2,r.2⟩
  refine ⟨z,f 1,⟨hk,neg_pos.mpr h0,?_,hs',?_⟩,?_,?_⟩
  · unfold z; linarith only [hD,he]
  · unfold z; linarith only [mul_lt_mul_of_pos_right hB (sq_pos_of_ne_zero hs')]
  · unfold z; linarith only [ht]
  funext i; fin_cases i <;> simp [z,Data.F,Chart.rect,ha,h7,h8,h9,h10,h11,hs']
  all_goals field_simp; linarith only [he]

theorem reach_data {f : U} (hn : NoOrbit f) (hr : profile f = (1,1,2,1)) :
    ∃ (z : Data) (d : ℝ), z.Good ∧ 0 < d+z.b ∧ JoinedIn U f.val (z.F d) := by
  obtain ⟨g,p,q,hj,h,hz⟩ := AlignTrio.reach hn hr
  have hidx := (Zeros.profile_index f.property).2
  have hl : leadingTag f = 2 := by
    simp only [profile,Zeros.counts,Prod.mk.injEq] at hr; omega
  obtain ⟨k,p,q,hh,hk,hpq,hy⟩ := horizontal hj.target_mem
    ((tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl) h hz
  have he := hj.trans hh
  obtain ⟨z,d,hz,hd,rfl⟩ := extract he.target_mem ((profile_eq (mk_eq_of_joined he.joined_subtype)).symm.trans hr)
    hk hpq hy
  exact ⟨z,d,hz,hd,he⟩

end Chambers.Trio
