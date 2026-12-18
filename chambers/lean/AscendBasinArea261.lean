import AscendSectors261
import AscendShelfDrift261

/-! Bounds common to all three normalized sink
charts. Their non-strict versions survive passage
to the zero-trace sheet. -/
open Set
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p : Params} {m : Plane}

structure Index (p : Params) : Prop where
  low : -(1/2)<p.q
  high : p.q<1/3
  ne : p.q≠0
  force : p.C≠0
  theta : 0<p.θ

structure Area (p : Params) : Prop extends Index p where
  strength : 5≤Focused.strength p
  alpha : 0≤p.α
  beta : 2*(1+p.A)*p.θ≤p.β
  cut : p.β*p.f p.p≤p.θ
  least : p.q<0 → (p.β+p.α)*p.f p.p≤p.θ
  top : p.C<0 → p.α≤p.A*(p.β-p.θ)

theorem Index.bank (h : Index p) : 0<1+2*p.q := by linarith only [h.low]
theorem Index.k_pos (h : Index p) : 0<p.k := by unfold Params.k;linarith only [h.high]
theorem Index.t_pos (h : Index p) : 0<p.t := inv_pos.mpr h.bank
theorem Index.right (h : Index p) : p.q<1 := by linarith only [h.high]

theorem large_A (h : 0<p.A) : p.pStar<p.p ↔ 5<Focused.strength p := by
  unfold Params.p Params.pStar Params.k Focused.strength
  rw [lt_div_iff₀ (add_pos zero_lt_one h)]
  constructor <;> intro hh <;> linarith only [hh]

theorem Area.large (h : Area p) : 2<p.A := by
  have hs := h.strength
  unfold Focused.strength at hs
  by_contra! hn
  have ht := mul_le_mul_of_nonneg_left hn h.bank.le
  linarith only [hs,ht,h.high]

theorem Area.pos (h : Area p) : 0<p.A := by linarith only [h.large]
theorem Area.range (h : Area p) : p.saddleRange := ⟨h.pos,h.k_pos.ne',h.ne,h.bank.ne'⟩
theorem Area.back (h : Area p) : p.θ<p.β := by linarith only [h.beta,h.theta,mul_pos h.pos h.theta]
theorem Area.room (h : Area p) : Shelf.room p p.A<0 := by
  have hh := mul_lt_mul_of_pos_left h.large h.k_pos
  unfold Shelf.room Params.k at *
  linarith only [hh,h.high]
theorem Area.decrease (h : Area p) : p.direction.A<0 := by
  rw [Shelf.step];exact div_neg_of_neg_of_pos h.room (add_pos zero_lt_one h.pos)

theorem deep (hp : p.admissible) (hb : (1+p.A)*125*p.k*p.θ/32<p.β)
    (he : p.C<0 → p.α≤p.A*(p.β-p.θ)) : Area p := by
  obtain ⟨ha,⟨hq,ht,hC,hu⟩,hα,hβ,hl,hf⟩ := hp
  have hh : 2<(125*p.k)/32 := by unfold Params.k;linarith only [ht]
  refine ⟨⟨by linarith,ht,hq.ne',hC,hu⟩,((large_A ha).mp hl).le,hα.le,?_,?_,fun h => (h.not_ge hq.le).elim,he⟩
  · linarith only [hb,mul_lt_mul_of_pos_left hh (mul_pos (add_pos zero_lt_one ha) hu)]
  exact (by linarith only [(lt_div_iff₀ (hu.trans hβ)).mp hf])

theorem negative (h : LeastBounds p) : Area p := by
  have hq : 0<1+p.q := by linarith only [h.left]
  have hk : 0<p.k := by unfold Params.k;linarith only [h.right]
  have ht : 0<1+2*p.q := by linarith only [h.left]
  have hC : 0<p.C := by
    have he := h.theta
    unfold Params.θ at he
    linarith only [he,div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h.right hq) (mul_pos hk (sq_pos_of_pos ht))]
  have hp : p.p<1 := (div_lt_one (add_pos zero_lt_one h.pos)).mpr (by linarith)
  have he : 0<p.k-p.p := by unfold Params.k;linarith only [h.right,hp]
  have hf : 0<p.f p.p := div_pos (mul_pos (sub_pos.mpr hp) he) hk
  have hw := h.low
  unfold Params.pStar at hw
  have hv : 1+p.k-p.p<3/2 := by unfold Params.k at hw ⊢;linarith only [hw,h.left]
  have hv : (1+p.k-p.p)^3<(3/2:ℝ)^3 := pow_lt_pow_left₀ hv (by linarith only [he]) (by decide)
  refine ⟨⟨h.left,by linarith only [h.right],h.right.ne,hC.ne',h.theta⟩,
    ((large_A h.pos).mp h.low).le,h.shift.le,?_,?_,fun _ => h.cut.le,fun e => (e.not_ge hC.le).elim⟩
  · linarith only [mul_lt_mul_of_pos_left hv h.back,h.index]
  linarith only [h.cut,mul_pos h.shift hf]

theorem area (h : SinkSide p) (s : Stack p m) : Area p := by
  rcases h with h|⟨h,ha⟩|h
  · exact negative h
  · obtain ⟨x,hx,hr⟩ := s.down_cross
    obtain ⟨G,hG,hP⟩ := hx.ray.orbit hx.zero hx.fix
    have hv : launch m x∈G∩markRay m := hG.symm ▸ mem_singleton _
    have hz := periodic_inside hP.periodic s.good (horiz p) hv.1
    have hg := strong_orbit hP.periodic hx.zero (horiz p) s.strong hz
    have ht := (s.indefinite_sink h).1
    have hb := ChamberInputs.indefinite_sink h (fun h => (ha.2.1.2.1.not_ge h).elim)
      ⟨s.good,ht⟩ hx.pos hg hP hr
    exact deep ha hb.2 (fun e => (e.not_ge h.2.1.le).elim)
  exact deep h.range h.index (fun _ => h.top.le)

end Chambers.Ascend.Basin