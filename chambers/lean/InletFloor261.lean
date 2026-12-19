import InletOpening261

/-! The infimum of B among unsolved split chambers is
    excluded by a uniform decrease at a limiting weak ray. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet} {Q N A:ℝ}
theorem Carries.birth (h:a.Carries f):
    ∀ᶠ t in 𝓝[>] (0:ℝ),0<t ∧ ∃x,Hit.Pointed (a.F t,x):=by
  have k:=h.choose
  have hh:=h.trap.birth k.weak (k.hl 0) (k.simple 0) (k.hp 0)
  have hc:Tendsto a.F (𝓝[>] (0:ℝ)) (𝓝 (a.F 0)):=(a.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 a.cap from Ioo_mem_nhdsGT k.size,hc.eventually hh] with t ht hg
  have he:=a.mark t
  obtain ⟨G,hG,hs⟩:=(hg ⟨he.1,ht.1.trans_eq he.2.1.symm⟩).self_of_nhds he.1
  obtain ⟨x,hx⟩:=k.route.crossing ht hG hs
  obtain ⟨y,hy⟩:=(Hit.seen k ht).mp ⟨x,G,hx⟩
  exact ⟨ht.1,_,hy.strong ht.1⟩
def rising (Q N A:ℝ) (f:Coeff):Set Steps:={z|z.1∈room Q N A f ∧ 0<z.2 ∧ ∃x,Hit.Pointed (z.1.F z.2,x)}
theorem rising_limit (h:a∈closure (room Q N A f)):(a,0)∈closure (rising Q N A f):=by
  have hs:room Q N A f⊆(fun b:Sheet=>(b,(0:ℝ))) ⁻¹' closure (rising Q N A f):=by
    intro b hb
    have he:Tendsto (fun t:ℝ=>(b,t)) (𝓝[>] (0:ℝ)) (𝓝 (b,0)):=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact isClosed_closure.mem_of_tendsto he (hb.1.birth.mono fun t ht=>subset_closure ⟨hb,ht⟩)
  exact closure_minimal hs (isClosed_closure.preimage (continuous_id.prodMk continuous_const)) h
theorem improve (hn:¬Origin f) (hA:0<A) (ha:a∈closure (room Q N A f)):∃b∈room Q N A f,b.B<a.B:=by
  obtain ⟨p,hR,hL,hC⟩:=border hn hA ha
  have db:a.db<0:=mul_neg_of_pos_of_neg p.bp hR.west
  have hp:=Hit.weak (a.mark 0).1 (a.mark 0).2.1 (p.pos.trans_eq (a.mark 0).2.2.symm) (p.plus hL)
  have hf:(0:ℝ)^2≤4*a.Δ:=by linarith only [p.pos]
  obtain ⟨l,hl,he⟩:=closure_filter (rising_limit ha)
  have hF:=((cont.tendsto (a,0)).mono_left hl)
  have hb:=((continuous_fst.tendsto (a,(0:ℝ))).mono_left hl)
  have ht:=((continuous_snd.tendsto (a,(0:ℝ))).mono_left hl)
  obtain ⟨y,hy⟩:=(he.mono fun _ h=>h.2.2).choice
  obtain ⟨x,hx,hy'⟩:=Hit.holds p le_rfl hf (fun _=>hL) hF hy
  obtain ⟨δ,hδ,hstep⟩:=hx.advance hf hp (a.descends p.1.1 p.bp hL hx.1 hx.2)
  obtain ⟨ε,hε,hs⟩:=p.opening hR hL hC
  let r:=min δ ε
  have hr:0<r:=lt_min hδ hε
  have hm:∀ᶠ b in 𝓝 a,b.B+r*a.db<a.B:=
    (cB.add continuous_const).continuousAt.eventually_lt_const (add_lt_of_neg_right a.B (mul_neg_of_pos_of_neg hr db))
  obtain ⟨⟨b,t⟩,⟨hh,hpos,_⟩,hu,hi,hj,hlt,hsmall⟩:=(he.and (hy.and
    (((hF.prodMk_nhds hy').eventually hstep).and ((hb.eventually hs).and
      ((hb.eventually hm).and (ht.eventually (eventually_lt_nhds zero_lt_one))))))).exists
  have H (u:ℝ) (hv:u∈Ioc 0 r):∃z,a.Vary.Fits b u z ∧ z.Supported ∧ A*z.B^3≤z.C:=by
    obtain ⟨hd,z,hz,hj⟩:=hj u ⟨hv.1,hv.2.trans (min_le_right ..)⟩ hh.1.choose hh.2.2.2.2
    have hn:∃x,Hit.Down (a.Vary.path b t u) x:=
      hi hu.2.2.1.2 u ⟨hv.1.le,hv.2.trans (min_le_left ..)⟩ (a.Vary.zero b t u)
    have hl:t^2<4*(b.Δ+u*a.de):=by
      change 0<t at hpos
      change t<1 at hsmall
      nlinarith only [hpos,hsmall,hd]
    exact ⟨z,hz,hz.support hpos hl hn,hj⟩
  obtain ⟨z,hz,hg⟩:=Vector.Fits.carry hh.1 hh.2.1 hr (fun u hu=>by
    obtain ⟨z,hz,hg,_⟩:=H u hu;exact ⟨z,hz,hg⟩)
  obtain ⟨w,hw,_,hk⟩:=H _ ⟨hr,le_rfl⟩
  rw [hw.2.2.2.1,hw.2.2.2.2.1,←hz.2.2.2.1,←hz.2.2.2.2.1] at hk
  have hB:z.B<b.B:=hz.2.2.2.1.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr db))
  exact ⟨z,⟨hg,hz.2.1,hz.2.2.1.trans hh.2.2.1,hB.le.trans hh.2.2.2.1,hk⟩,hz.2.2.2.1.trans_lt hlt⟩
theorem Carries.split_origin (h:a.Carries f) (hs:a.Split):Origin f:=by
  by_contra hn
  have p:=h.choose.plateau hs
  let A:=a.C/a.B^3
  have hA:0<A:=div_pos p.cp (pow_pos p.bp _)
  have hu:a∈room a.q a.B A f:=⟨h,hs,rfl,le_rfl,(div_mul_cancel₀ _ (pow_ne_zero _ p.bp.ne')).le⟩
  obtain ⟨z,hz,hmin⟩:=(room_compact p.1.1).exists_isMinOn ⟨a,subset_closure hu⟩ cB.continuousOn
  obtain ⟨w,hw,hlt⟩:=improve hn hA hz
  exact hlt.not_ge (hmin (subset_closure hw))
theorem Carries.split_join (h:a.Carries f) (k:b.Carries g) (hs:a.Split) (ht:b.Split):JoinedIn U f g:=
  (h.split_origin hs).join (k.split_origin ht)
end Sheet
end Chambers.Sct.Inlet
