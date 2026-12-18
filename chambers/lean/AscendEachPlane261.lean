import AscendEachFlow261
import AscendEachBalance261

/-! Plane coordinates at fixed initial saddle gap. The
    residuals have an affine difference along this plane. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {x : U} {b : FourCycles.Positive.Profile} {a d : ℝ}

def depth (p : Params) := slack p/(-p.θ)
def product (p : Params) := level p*J p/B p
def speed (p : Params) := 2*product p/J p-1
def opening (p : Params) := (1-p.A)*speed p-depth p

theorem Plank.delta (h : Plank p b) : depth p=b.S-b.ρ+p.A-1 := by
  unfold depth
  rw [h.slack,←h.u_eq,mul_div_cancel_left₀ _ b.u_pos.ne',FourCycles.Positive.Profile.s,
    FourCycles.Positive.Profile.d,h.A]
  ring

theorem Plank.prod (h : Plank p b) : product p*p.A=b.ρ*b.S := by
  have := (bounds h.band.toLargerSide).1
  have := (bounds h.band.toLargerSide).2.2.1
  have := h.band.pos
  unfold product
  rw [h.eq]
  field_simp

theorem Plank.rate (h : Plank p b) : 0<speed p := by
  have hv : 1≤product p := (le_of_mul_le_mul_right (by
    rw [h.prod,one_mul]
    exact h.upper.trans (le_mul_of_one_le_right b.ρ_pos.le h.lower)) h.band.pos)
  obtain ⟨_,_,ha,hb,_⟩ := bounds h.band.toLargerSide
  unfold speed
  rw [sub_pos,lt_div_iff₀ (zero_lt_one.trans ha)]
  linarith only [hv,hb]

theorem Plank.flow (h : Plank p b) : OneEach.flow p=(-p.θ)*opening p := by
  let w := h.band.toLargerSide
  unfold OneEach.flow rail₀ opening speed
  rw [(horizontal w h.toRepresents _).2,h.delta,theta w]
  have := (bounds w).1
  have := (bounds w).2.2.1
  unfold product;field_simp;ring

theorem Plank.heat (h : Plank p b) :
    p.R p.A=(-p.θ)*p.A*(product p-1-depth p) ∧
    p.R (-1)=(-p.θ)*(p.A*(product p-1)+depth p) := by
  rw [(Fence.Two.levels h.toRepresents).1,(Fence.Two.levels h.toRepresents).2,
    h.delta,←h.u_eq,FourCycles.Positive.Profile.s,FourCycles.Positive.Profile.d,h.A]
  constructor <;> linear_combination -b.u*h.prod

theorem Strong.span (h : Strong p) :
    1<product p ∧ -p.A*(product p-1)<depth p ∧ depth p<product p-1 := by
  obtain ⟨b,hb⟩ := h.plank
  have he := pos_of_mul_pos_right (hb.heat.1.symm.trans_gt h.top) (mul_pos (neg_pos.mpr h.theta) h.pos).le
  have hh := pos_of_mul_pos_right (hb.heat.2.symm.trans_gt h.bottom) (neg_pos.mpr h.theta).le
  have hz : 0<(1+p.A)*(product p-1) := by linarith only [he,hh]
  exact ⟨sub_pos.mp (pos_of_mul_pos_right hz (add_pos zero_lt_one h.pos).le),by linarith only [hh],sub_pos.mp he⟩

def place (p : Params) (a d : ℝ) : Base :=
  (a,weight p*(1-a)-p.θ*(a-1-d),(1+p.q)*((1-a)^2+a/p.k)/(1+2*p.q)^2-p.θ*a*product p)

theorem Plank.place (h : Plank p b) : OneEach.place p p.A (depth p)=base p := by
  rw [←lift_eq h.band.toLargerSide.hp h.toRepresents]
  unfold OneEach.place lift
  rw [h.delta]
  refine Prod.ext rfl (Prod.ext (by ring) ?_)
  simp only [Params.k]
  linear_combination -p.θ*h.prod

theorem geometry (h : Plank (fit p (place p a d)) b) :
    let r := fit p (place p a d)
    depth r=d ∧ product r=product p := by
  let r := fit p (place p a d)
  have hp : 0<a := h.band.pos
  have hk : p.θ<0 := h.band.theta
  have he := congrArg (fun v : Base=>v.2.1) h.place
  have hj := congrArg (fun v : Base=>v.2.2) h.place
  change weight p*(1-a)-p.θ*(a-1-depth r)=weight p*(1-a)-p.θ*(a-1-d) at he
  change _-p.θ*a*product r=_-p.θ*a*product p at hj
  have hd : p.θ*depth r=p.θ*d := by linarith only [he]
  refine ⟨mul_left_cancel₀ hk.ne hd,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hk.ne hp.ne')
  exact sub_right_inj.mp hj

theorem level_eq {p r : Params} (h : LargerSide p) (hq : p.q=r.q) (hC : p.C=r.C)
    (he : product p=product r) : level p=level r := by
  have hb : B p=B r := by simp only [B,τ,Bautin.Sky.Press.north,Params.k,hq,hC]
  have hj : J p=J r := by simp only [J,hq]
  unfold product at he
  rw [←hb,←hj] at he
  have hk := bounds h
  exact mul_right_cancel₀ (zero_lt_one.trans hk.2.2.1).ne'
    ((div_left_inj' (show B p≠0 by linarith only [hk.1])).mp he)

theorem Close.no_front (h : Close x p) (hl : level p<1) (hf : opening p≤0) :
    ¬Nonempty (Bautin.Sky.Flight p) := by
  rintro ⟨u⟩
  let g := h.plank.choose_spec
  have ht := (g.mixed u).2 hl
  rw [g.flow] at ht
  exact ht.not_ge (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h.side.theta.le) hf)

theorem Close.no_back (h : Close x p) (hl : level p<1) (hf : 0≤opening p) :
    ¬Nonempty (Bautin.Sky.Flight p.flipped) := by
  rintro ⟨u⟩
  have ht := (h.flip.plank.choose_spec.mixed u).2 ((flip_level h.side).trans_lt hl)
  rw [flip_flow h.side,h.plank.choose_spec.flow,div_pos_iff_of_pos_right h.side.pos,neg_pos] at ht
  exact ht.not_ge (mul_nonneg (neg_nonneg.mpr h.side.theta.le) hf)

end Chambers.Ascend.Duets.OneEach