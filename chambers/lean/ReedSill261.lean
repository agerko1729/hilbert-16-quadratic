import ReedOmen261

/-! The opposite minimum lies strictly above −1.
    At a fixed homogeneous part and maximal A,
    a simultaneous weak limit and opposite
    contact would already force a lower zero. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p q:Params}
theorem short (h:Well p) (ha:2≤p.A) (hw:Wire.Wall p y):y<1:=by
  have hp:=estimates _ h.bound
  have he:0<p.C:=h.mode.2.1
  have hq:0<p.q:=h.mode.2.2.1
  have ht:0<p.t:=by unfold Params.t;positivity
  have hh:2*p.q*p.A*p.t<p.A-1:=by
    rw [Params.t,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [ha,h.bound.1.2.1]
  have hf:2*c₂ p<c₁ p:=by
    unfold c₁ c₂
    linarith only [mul_lt_mul_of_pos_right hh (mul_pos h.mode.1 ht)]
  by_contra! hn
  have hy:=hw.1
  linarith only [hw.balance h,hf,mul_le_mul_of_nonneg_left hn hp.2.2.1.le,
    mul_pos he (pow_pos hy 4),mul_neg_of_neg_of_pos hp.1 (pow_pos hy 3)]

theorem heights (hp:p.indefinite) (hl:0<p.α) (_hb:0<p.β) (hs:0<Fade.score p)
    (hq:ChamberWeakWall.Wall q) (ha:p.A=q.A) (he:p.C=q.C) (hu:p.q=q.q) (hy:y∈Ioo (-1) 0):
    p.R y<q.R y:=by
  have hc:p.θ=q.θ:=by simp only [Params.θ,Params.k,he,hu]
  have ht:p.f p.p=q.f q.p:=by simp only [Params.f,Params.k,Params.p,ha,hu]
  have hw:q.f q.p=q.θ/q.β:=by rw [hq.cubic,mul_div_cancel_left₀ _ hq.bp.ne']
  rw [Fade.score,sub_pos,ht,hw,←hc] at hs
  have hi:p.β<q.β:=by
    by_contra! hn
    exact hs.not_ge (div_le_div_of_nonneg_left (Saddle.theta_pos p hp).le hq.bp hn)
  have hj:1+2*p.q≠0:=by rw [hu];exact hq.q2.ne'
  have hr:p.R y-q.R y=(q.A-y)*(p.β-q.β)-(1+y)*p.α:=by
    rw [p.R_expand hy.2.ne,q.R_expand hy.2.ne,p.interpolate_j hp.1 hj,q.interpolate_j hq.apos hq.q2.ne',
      p.interpolate_e hp.1 hj,q.interpolate_e hq.apos hq.q2.ne',hq.zero,show p.t=q.t by simp only [Params.t,hu],hu,he,ha]
    ring
  linarith only [hr,mul_neg_of_pos_of_neg (sub_pos.mpr (hy.2.trans hq.apos)) (sub_neg.mpr hi),
    mul_pos (show 0<1+y by linarith only [hy.1]) hl]

def Below (f:Coeff) (u v:Site):=∃ᶠ w in 𝓝 v,w∈zone f u ∧ w.2.1≤v.2.1
theorem Below.ridge (hi:Below f u v):v∈ridge f u:=mem_closure_iff_frequently.mpr (hi.mono fun _ h=>h.1)
theorem Roof.sill (h:Roof f u) (hi:Below f u v) (hk:Fade.Proper v):Dry v:=by
  intro y hy he
  let p:=decode v
  have hw:Wire.Wall p (-y):=⟨neg_pos.mpr hy,by rwa [neg_neg]⟩
  obtain ⟨eq,hA⟩:=h.skeleton hi.ridge
  have hh: -1<y:=by linarith only [short hk.well hA hw]
  obtain ⟨s,hs,hs'⟩:=ChamberWeakPath.opens hk.1 (x:=0) le_rfl hk.2.1 _ hw.1 hw.2
    (hw.at_min hk.well) (fun _=>y) (by fun_prop) (neg_neg _).symm
  let L:=ChamberWeakPath.curve p 0
  let R(t:ℝ):=(L t).R y
  have hr:R 0=0:=by unfold R L;rw [ChamberWeakPath.at_zero hk.1];exact he
  have hv:∀ᶠ t in 𝓝 (0:ℝ),t≤0 → R t≤0:=by
    filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (hs.trans_eq hs'.deriv.symm) hr] with t ht hz
    rcases hz.eq_or_lt with rfl|hl
    · exact hr.le
    rw [sub_zero,sign_neg hl] at ht;exact (sign_eq_neg_one_iff.mp ht).le
  have ht:Tendsto (fun w:Site=>w.2.1-v.2.1) (𝓝 v) (𝓝 0):=by simpa using (continuousAt_snd (p:=v)).fst.tendsto.sub_const v.2.1
  obtain ⟨w,⟨hw,hle⟩,hg,hj⟩:=(hi.and_eventually (ht.eventually ((ChamberWeakPath.retains hk.1 0).and hv))).exists
  have hh':w.1=v.1:=hw.1.symm.trans eq
  let q:=L (w.2.1-v.2.1)
  have ha:(decode w).A=q.A:=by change w.2.1=v.2.1+(w.2.1-v.2.1);ring
  have hc:(decode w).C=q.C:=by simp [q,L,p,ChamberWeakPath.curve,decode,hh']
  have hq:(decode w).q=q.q:=congrArg Prod.fst hh'
  have hd:=h.pressure hw
  have hb:0<(decode w).β:=(mul_pos (add_pos one_pos hw.2.well.mode.1) hw.2.well.bound.1.2.2.2).trans hw.2.excess
  exact (heights hw.2.well.mode hw.2.active hb (sub_pos.mpr hd.1.2.2.2.2.2) hg ha hc hq ⟨hh,hy⟩).not_ge
    ((hj (sub_nonpos.mpr hle)).trans (hw.2.well.opposite y hy))

end Chambers.Sct.Jump.Reed
