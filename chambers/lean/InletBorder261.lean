import InletHalve261

/-! A compact slice with positive margin even on the
    boundary along which the passive equilibria collide. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet} {Q N A:ℝ}
@[fun_prop] theorem cq:Continuous q:=by unfold q;fun_prop
@[fun_prop] theorem cu:Continuous u:=by unfold u;fun_prop
@[fun_prop] theorem cv:Continuous v:=by unfold v;fun_prop
@[fun_prop] theorem cw:Continuous w:=by unfold w;fun_prop
@[fun_prop] theorem cB:Continuous B:=by unfold B;fun_prop
@[fun_prop] theorem cC:Continuous C:=by unfold C;fun_prop
@[fun_prop] theorem cΔ:Continuous Δ:=by unfold Δ;fun_prop
@[fun_prop] theorem cP:Continuous P:=by unfold P;fun_prop
@[fun_prop] theorem cZ:Continuous Z:=by unfold Z;fun_prop
@[fun_prop] theorem cΛ:Continuous Λ:=by unfold Λ;fun_prop
def room (Q N A:ℝ) (f:Coeff):Set Sheet:={a|a.Carries f ∧ a.Split ∧ a.q=Q ∧ a.B≤N ∧ A*a.B^3≤a.C}
theorem room_compact (hq:0<Q):IsCompact (closure (room Q N A f)):=by
  let D:= -N/Q
  let K:Set Sheet:= (Icc Q Q ×ˢ Icc D 0) ×ˢ (Icc D 0 ×ˢ Icc (0:ℝ) 1)
  have hc:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  apply hc.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hc.isClosed
  rintro a ⟨h,s,e,hn,_⟩
  have hp:=h.choose.plateau s
  have hh:D≤a.u:=by
    unfold D
    rw [div_le_iff₀ hq]
    unfold B at hn
    rw [e] at hn
    have hi:0<1-a.v-a.w:=by linarith only [s.1,s.2.2]
    linarith only [hn,mul_pos hq hi]
  exact ⟨⟨⟨e.ge,e.le⟩,hh,hp.un.le⟩,⟨hh.trans hp.2.1,s.1.le⟩,s.2.1.le,s.2.2.le⟩
theorem border (hn:¬Origin f) (hA:0<A) (ha:a∈closure (room Q N A f)):
    a.Plateau ∧ a.Rich ∧ 0<a.Λ ∧ A*a.B^3≤a.C:=by
  obtain ⟨l,hl,hm⟩:=closure_filter ha
  have hd:=hm.mono fun _ h=>h.1.required h.2.1 hn
  have e:a.q=Q:= (isClosed_eq cq continuous_const).mem_of_tendsto (tendsto_id.mono_left hl)
    (hm.mono fun _ hh=>hh.2.2.1)
  obtain ⟨b,hb,hb'⟩:=(hm.and hd).exists
  have he:b.q=a.q:=hb.2.2.1.trans e.symm
  have hq:a.q∈Ioo 0 1:=he ▸ hb.1.choose.1
  have hr:a.q<1/3:=he ▸ hb'.1.1
  have bound {g h:Sheet→ℝ} (hg:Continuous g) (hh:Continuous h) (w:∀ᶠ i in (l:Filter Sheet),g i≤h i):g a≤h a:=
    (isClosed_le hg hh).mem_of_tendsto (tendsto_id.mono_left hl) w
  have h₁:a.u≤a.v:=bound cu cv (hm.mono fun _ h=>h.1.choose.2.1.le)
  have h₂:a.v≤0:=bound cv continuous_const (hm.mono fun _ h=>h.2.1.1.le)
  have h₃:0≤a.w:=bound continuous_const cw (hm.mono fun _ h=>h.2.1.2.1.le)
  have h₄:a.w≤1:=bound cw continuous_const (hm.mono fun _ h=>h.2.1.2.2.le)
  have hB:4-2*a.q≤a.B:=bound (g:=fun z=>4-2*z.q) (by fun_prop) cB (hd.mono fun _ h=>h.1.2.1)
  have hD:1≤a.Δ:=bound continuous_const cΔ (hd.mono fun _ h=>h.1.2.2)
  have hC:A*a.B^3≤a.C:=bound (g:=fun z=>A*z.B^3) (by fun_prop) cC (hm.mono fun _ h=>h.2.2.2.2)
  have hL:a.C/2≤a.Λ:=bound (g:=fun z=>z.C/2) (by fun_prop) cΛ (hd.mono fun _ h=>h.2)
  have bp:0<a.B:=by linarith only [hB,hr]
  have cp:0<a.C:=(mul_pos hA (pow_pos bp _)).trans_le hC
  have hv:a.v≠0:=by intro he;simp [C,he] at cp
  have hw:a.w≠0:=by intro he;simp [C,he] at cp
  have hw':a.w≠1:=by intro he;norm_num [Δ,he] at hD
  exact ⟨⟨hq,h₁,h₂.lt_of_ne hv,h₃.lt_of_ne hw.symm,h₄.lt_of_ne hw'⟩,⟨hr,hB,hD⟩,(half_pos cp).trans_le hL,hC⟩
end Sheet
end Chambers.Sct.Inlet
