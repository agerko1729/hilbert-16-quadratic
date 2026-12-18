import NodePair261

open Set Function
noncomputable section
namespace Chambers.Node.Pair
open Chambers.Affine

theorem singleton_bar {f : Coeff} {n : ℕ} (hf : f ∈ Locus 0 n) (hp : At f 0) :
    ∃ p, p ≠ 0 ∧ vel f p = 0 ∧ ∀ q, vel f q = 0 → q ≠ 0 → q = p := by
  have he := hp.count ((infinity_regular_iff _).mp hf.1).1
  rw [hf.2.1] at he
  obtain ⟨s,hs⟩ := ncard_eq_one.mp (show (Zeros.saddles f).ncard = 1 by omega)
  have hz : s ∈ Zeros.saddles f := by simp [hs]
  have hn : s ≠ 0 := by rintro rfl; exact hp.2.1.not_gt hz.2
  refine ⟨s,hn,hz.1,?_⟩
  intro q hq h'
  have hg : q ∈ Zeros.saddles f := ⟨hq,hp.2.2.2.2 q hq h'⟩
  simpa [hs] using hg

private theorem solve {f : Coeff} (h₀ : At f 0) (h₁ : vel f axis = 0) :
    ∃ A r, Nodal A ∧ f = make A r := by
  let A := jac f 0
  have hA := h₀.nodal
  let u := act (inv A) (f 3,f 9)
  let v := act (inv A) (f 4,f 10)
  have hu : act A u = (f 3,f 9) := act_inv _ _ hA.1.ne'
  have hv : act A v = (f 4,f 10) := act_inv _ _ hA.1.ne'
  have ha : A = ((f 1,f 7),(f 2,f 8)) := by simp [A,jac]
  rw [ha] at hu hv
  have h₃ : f 3 = f 1*u.1 + f 2*u.2 := congrArg Prod.fst hu.symm
  have h₉ : f 9 = f 7*u.1 + f 8*u.2 := congrArg Prod.snd hu.symm
  have h₄ : f 4 = f 1*v.1 + f 2*v.2 := congrArg Prod.fst hv.symm
  have h₁₀ : f 10 = f 7*v.1 + f 8*v.2 := congrArg Prod.snd hv.symm
  have hx := congrArg Prod.fst h₀.1
  have hy := congrArg Prod.snd h₀.1
  have hz := congrArg Prod.fst h₁
  have hw := congrArg Prod.snd h₁
  simp [vel,hom,axis] at hx hy hz hw
  have h₅ : f 5 = -f 2 := by linarith only [hx,hz]
  have h₁₁ : f 11 = -f 8 := by linarith only [hy,hw]
  refine ⟨A,(u,v),hA,pair_inj ?_⟩
  funext z
  rw [make,leftPair_spec]
  ext <;> simp [pairH,hom,ha,act,core,hx,hy,h₃,h₉,h₄,h₁₀,h₅,h₁₁] <;> ring

private lemma distinct_zero {r : Matrix2} (y : ℝ)
    (he : W r (1,y) = 0) (hn : hom (core r) (1,y) 0 ≠ 0) :
    ∃ p : Plane, p.1 ≠ 0 ∧ vel (core r) p = 0 := by
  let v := hom (core r) (1,y) 0
  have hh := ang_core r (1,y)
  rw [he,mul_zero] at hh
  change 1*v.2-y*v.1=0 at hh
  have hz : v.1 ≠ 0 := by
    intro h'
    have ht : v.2 = 0 := by simpa [h'] using hh
    exact hn (Prod.ext h' ht)
  let t := -1/v.1
  have ht : t ≠ 0 := div_ne_zero (by norm_num) hz
  refine ⟨(t,t*y),ht,?_⟩
  have he' : hom (core r) (t,t*y) 0 = (t^2*v.1,t^2*v.2) := by
    simpa only [mul_one,mul_zero] using hom_scale (core r) (1,y) 0 t
  rw [vel_core,he']
  apply Prod.ext
  · change t + t^2*v.1 = 0
    unfold t; field_simp; ring
  · change t*y + t^2*v.2 = 0
    unfold t; field_simp; linarith only [hh]

theorem shape_of_locus {A r : Matrix2} {n : ℕ} (hf : make A r ∈ Locus 0 n)
    (hp : At (make A r) 0) : Shape r := by
  obtain ⟨s,_,_,hs⟩ := singleton_bar hf hp
  have hh := hs axis (zero_axis _ _) axis_ne
  subst s
  have ha := hp.nodal
  rw [jac_origin] at ha
  have hz := hp.2.2.2.2 _ (zero_axis _ _) axis_ne
  rw [det_axis] at hz
  have h₁ : 0 < 1+r.2.1 := by
    by_contra! hn
    exact hz.not_ge (mul_nonneg ha.1.le (neg_nonneg.mpr hn))
  have hn (y : ℝ) : W r (1,y) ≠ 0 := by
    intro he
    have hl := ((infinity_regular_iff _).mp hf.1).1 (1,y) (by simp)
    have hk : hom (core r) (1,y) 0 ≠ 0 := by
      intro ht; exact hl (by rw [make,SaddleForm.left_spec,ht,act_zero])
    obtain ⟨p,hp',hv⟩ := distinct_zero y he hk
    have hq := hs p (by rw [make,SaddleForm.vel_left,hv,act_zero])
      (by intro e; exact hp' (congrArg Prod.fst e))
    exact hp' (congrArg Prod.fst hq)
  apply Test.shape
  refine ⟨h₁,?_⟩
  let u := 1+r.2.1
  let k := r.2.2-r.1.1
  let v := r.1.2
  change 0 < u at h₁
  change k^2 < -4*v*u
  by_contra! ht
  have hd := Real.sq_sqrt (show 0 ≤ k^2+4*v*u by linarith only [ht])
  let t := (k+Real.sqrt (k^2+4*v*u))/(2*u)
  apply hn t
  change v*1^2+k*1*t-u*t^2 = 0
  unfold t
  generalize Real.sqrt (k^2+4*v*u) = w at hd ⊢
  field_simp
  nlinarith only [hd]

theorem extraction {f : Coeff} {n : ℕ} (hf : f ∈ Locus 0 n)
    (h₀ : At f 0) (h₁ : vel f axis = 0) :
    ∃ A r, Nodal A ∧ Shape r ∧ f = make A r := by
  obtain ⟨A,r,hA,rfl⟩ := solve h₀ h₁
  exact ⟨A,r,hA,shape_of_locus hf h₀,rfl⟩

theorem join_frames {f : Coeff} {n : ℕ} (hf : f ∈ Locus 0 n) (h₀ : At f 0)
    {M : Matrix2} (hM : 0 < determinant M) (hq : vel f M.2 = 0) :
    ∃ A r, Nodal A ∧ Shape r ∧ Pushes (inv M) 0 f (make A r) ∧
      JoinedIn (Locus 0 n) f (make A r) := by
  let g := change (inv M) 0 f
  have ht := det_inv_pos hM
  have hw : JoinedIn (Locus 0 n) f g := Node.joined_change hf ht 0
  have hp : Pushes (inv M) 0 f g := change_spec _ _ _ ht.ne'
  have hp' := h₀.push hp
  rw [act_zero,zero_add] at hp'
  have he : act M axis = M.2 := by simp [act,axis]
  have he' := hp.forward M.2
  rw [hq,act_zero,←he,inv_act _ _ hM.ne',add_zero] at he'
  obtain ⟨A,r,hA,hr,hg⟩ := extraction hw.target_mem hp' he'
  exact ⟨A,r,hA,hr,hg ▸ hp,hg ▸ hw⟩

theorem normalize {f : Coeff} {n : ℕ} (hf : f ∈ Locus 0 n) :
    ∃ A r, Nodal A ∧ Shape r ∧ JoinedIn (Locus 0 n) f (make A r) := by
  obtain ⟨g,hg,hj⟩ := join_origin hf
  obtain ⟨q,hq,hv,_⟩ := singleton_bar hj.target_mem hg
  let M := (-perp q,q)
  have hM : 0 < determinant M := by
    rw [show determinant M = Affine.sq q by simp [M,Affine.sq,perp,determinant,wedge]; ring]
    exact sq_pos hq
  obtain ⟨A,r,hA,hr,_,hw⟩ := join_frames hj.target_mem hg hM hv
  exact ⟨A,r,hA,hr,hj.trans hw⟩

end Chambers.Node.Pair
