import CoveDecay261

/-! Transverse response in physical time follows from
    the vanishing weighted distances at both ends.
    Adapted from ChamberAffineMotion. -/
open Set Filter Topology
open ChamberAffineAct
open ChamberAffineSmall (H P)
open ChamberAffineMotion (X Y aux)
noncomputable section
namespace ChamberAffineSlow
variable {r K:ℝ}
namespace Arc
variable (a:Arc r K) {q:ℝ} {l:Filter ℝ} {m n:ℝ→ℝ}
theorem endpoint (e:a.Ray l q) (hf:Tendsto (fun t=>a.w t*a.f t) l (𝓝 0))
    (hg:Tendsto (fun t=>a.w t*a.g t) l (𝓝 0))
    {x y:ℝ} (hm:Tendsto m l (𝓝 x)) (hn:Tendsto n l (𝓝 y)):
    Tendsto (a.residual m n) l (𝓝 0):=by
  have hr:=a.range.pos
  have hz: -r<1:=by linarith
  have hF:Tendsto (fun t=>a.w t*a.F t) l (𝓝 0):=by
    have ht:=hg.neg.sub ((a.balance e).mul hf)
    simp only [neg_zero,mul_zero,sub_zero] at ht
    exact ht.congr' (.of_forall fun t=>by dsimp only;rw [a.forward];ring)
  have hV:Tendsto (fun t=>a.w t*a.V t) l (𝓝 0):=by
    have ht:=(a.speed e).neg.mul hf
    rw [mul_zero] at ht
    exact ht.congr' (.of_forall fun t=>by dsimp only;rw [a.backward];ring)
  have th:HasDerivAt (T r (c r)) (Gr r 1 + c r*G r 1) 1 :=
    ((dz_Hr hr hz).add ((dz_H hr hz).const_mul (c r))).add_const (s₀ r)
  have ht:=a.limit_slope e th
  rw [terminal (ChamberAffineSmall.height_pos hr)] at ht
  have hs:Tendsto (fun t=>a.w t*T r (c r) (a.z t)) l (𝓝 0):=by
    have hk:=ht.neg.mul hf
    simp only [mul_zero,sub_zero] at hk
    refine hk.congr' (.of_forall fun t=>?_ )
    have hu:a.z t-1≠0:=(sub_neg.mpr (a.side t).2).ne
    dsimp only [f]
    field_simp;ring
  have he:=((hm.mul hV).sub (hn.mul hF)).sub (e.vr.mul ((hF.const_mul (c r)).add hs))
  simp only [mul_zero,sub_zero,zero_add] at he
  exact he.congr' (.of_forall fun t=>by dsimp only [residual,F,V,B,aux];ring)

private theorem anti {s : Set ℝ} (cv : Convex ℝ s)
    (hb : ∀ t ∈ s, ∃ s,a.Vary m n t s) : AntitoneOn (a.residual m n) s := by
  refine antitoneOn_of_deriv_nonpos cv
    (fun x hx => (a.derivative (hb x hx).choose_spec).continuousAt.continuousWithinAt)
    (fun x hx => (a.derivative (hb x (interior_subset hx)).choose_spec).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(a.derivative (hb x (interior_subset hx)).choose_spec).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos (a.kp x) (a.wp x)) (a.vp x)).le
    (nonpos a.range (a.side x).1 (a.side x).2)

theorem outgoing (e : a.Ray atBot q)
    (hb : ∀ t ≤ 0, ∃ s,a.Vary m n t s)
    {x y : ℝ} (hm : Tendsto m atBot (𝓝 x)) (hn : Tendsto n atBot (𝓝 y)) :
    a.residual m n 0 < 0 := by
  obtain ⟨hf,hg⟩:=a.outbound e
  have hl := a.endpoint e hf hg hm hn
  obtain ⟨s,hs⟩ := eventually_atBot.1 (e.zr.eventually (lt_mem_nhds zero_lt_one))
  let b := min s 0
  have h₀ : b ≤ 0 := min_le_right _ _
  have hpos (t) (ht : t ≤ b) : 0 < a.z t := hs _ (ht.trans (min_le_left _ _))
  have hmono := a.anti (convex_Iic 0) hb
  have hdec : StrictAntiOn (a.residual m n) (Iic b) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic _) (fun t ht =>
      (a.derivative (hb t (ht.trans h₀)).choose_spec).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' : t ∈ Iic b := interior_subset ht
    rw [(a.derivative (hb t ((show t ≤ b from ht').trans h₀)).choose_spec).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (a.kp t) (a.wp t)) (a.vp t))
      (negative a.range (a.side t).1 (a.side t).2 (hpos _ ht').ne').2
  have h₁ : b-1 < b := by linarith
  have h₂ : a.residual m n (b-1) ≤ 0 := ge_of_tendsto hl
    ((eventually_lt_atBot (b-1)).mono (fun t ht => (hdec (ht.trans h₁).le h₁.le ht).le))
  exact lt_of_le_of_lt (hmono h₀ (le_refl (0:ℝ)) h₀) ((hdec h₁.le (le_refl b) h₁).trans_le h₂)

theorem incoming (e : a.Ray atTop q)
    (hb : ∀ t, 0 ≤ t → ∃ s,a.Vary m n t s)
    {x y : ℝ} (hm : Tendsto m atTop (𝓝 x)) (hn : Tendsto n atTop (𝓝 y)) :
    0 ≤ a.residual m n 0 := by
  have hd:=a.inbound e
  have hf:Tendsto (fun t=>a.w t*a.f t) atTop (𝓝 0):=by simpa only [f,g,zero_mul] using hd.mul (e.zr.const_sub 1)
  have hg:Tendsto (fun t=>a.w t*a.g t) atTop (𝓝 0):=by simpa only [f,g,zero_mul] using hd.mul (e.vr.const_sub (vS r K))
  have hl := a.endpoint e hf hg hm hn
  have hmono := a.anti (convex_Ici 0) hb
  exact le_of_tendsto hl ((eventually_ge_atTop 0).mono (fun t ht => hmono (le_refl (0:ℝ)) ht ht))

structure Families (m n x y : ℝ → ℝ) : Prop where
  left : ∀ t ≤ 0, ∃ s,a.Vary m n t s
  right : ∀ t, 0 ≤ t → ∃ s,a.Vary x y t s
  ul : ∃ g, a.Ray atBot g
  sl : ∃ g, a.Ray atTop g
  dm : ∃ b, Tendsto m atBot (𝓝 b)
  dn : ∃ b, Tendsto n atBot (𝓝 b)
  dx : ∃ b, Tendsto x atTop (𝓝 b)
  dy : ∃ b, Tendsto y atTop (𝓝 b)

/-- Normal response at any point of the loop, in the clockwise chart. -/
theorem physical {x y : ℝ → ℝ} (p : a.Families m n x y) :
    (m 0-x 0)*a.V 0 - (n 0-y 0)*a.F 0 < 0 := by
  obtain ⟨u,eu⟩ := p.ul
  obtain ⟨v,ev⟩ := p.sl
  have ho := a.outgoing eu p.left p.dm.choose_spec p.dn.choose_spec
  have hi := a.incoming ev p.right p.dx.choose_spec p.dy.choose_spec
  unfold residual at ho hi
  have hh := (mul_lt_mul_iff_of_pos_left (a.wp 0)).mp (ho.trans_le hi)
  linarith


end Arc
end ChamberAffineSlow
