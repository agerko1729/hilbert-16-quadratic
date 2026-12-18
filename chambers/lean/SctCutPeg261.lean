import SctCutPass261

/-! The two lines tangent to the saddle branches
    bound the whole radial disk. Displacing each
    line slightly gives a strict one-way barrier. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
open Dulac (V)
variable {P : Base} {c : ℝ} {K : Set Plane}

def pointsTo (P : Base) (u : Plane) (c : ℝ) := ∀ p : Plane,p≠0 → c*R P u p<0

theorem pointsTo.side {u : Plane} (h : pointsTo P u c) (hk : Guard P.W K) :
    ∀ p∈closure (inner K),0<V u p := by
  obtain ⟨v,hv,he⟩:=Dulac.Certificate.perp u
  apply hk.divisor (V u) ((smoothV u).differentiable one_ne_zero) (left_ne_zero_of_mul (h _ hv).ne) _ hv
  · intro t _
    have hz : Angle.along u (t • v)=0 := by simp [Angle.along] at *;linear_combination t*he
    simp [V,hz]
  intro p hp
  rw [derivV,residual,hp,mul_zero,zero_add]
  exact h p (fun he=>by simp [he,V,Angle.along] at hp)

def eigen (P : Base) (c : ℝ) := c^2=P.d*c+P.a

theorem eigen.slanted (h : eigen P c) (hg : SecWeak.Gap P.a P.b (-P.h)) :
    ∀ᶠ μ in 𝓝[<] (1:ℝ),pointsTo P (-μ,c) c := by
  let y := fun μ=>c*(μ*(P.h-P.d+c)+c*P.b)
  have hy : 0<y 1 := by
    have hp:=hg.pos (p:=(1,-c)) (by simp)
    unfold SecWeak.D at hp;unfold y eigen at *
    linarith only [hp,h]
  have he : c≠0 := by rintro rfl;unfold eigen at h;linarith only [h,hg.1]
  have hc : Continuous (fun μ=>4*y μ-(1-μ)*(P.a+μ)^2) := by unfold y;fun_prop
  have hi : 0<4*y 1-(1-1)*(P.a+1)^2 := by linarith only [hy]
  filter_upwards [self_mem_nhdsWithin,(hc.continuousAt.eventually_const_lt hi).filter_mono nhdsWithin_le_nhds] with μ hm hh p hp
  have ha : 0<c^2*(1-μ) := mul_pos (sq_pos_of_ne_zero he) (sub_pos.mpr hm)
  have hs : SecWeak.Gap (c^2*(1-μ)) (y μ) (c*(1-μ)*(P.a+μ)) :=
    ⟨ha,by linarith only [mul_pos ha hh]⟩
  have he : c*R P (-μ,c) p= -SecWeak.D (c^2*(1-μ)) (y μ) (c*(1-μ)*(P.a+μ)) p := by
    simp [R,Angle.along,Affine.perp,hom,Base.W,SecWeak.S,SecWeak.D,y]
    unfold eigen at h
    linear_combination -c*p.1*p.2*h
  exact he.trans_lt (neg_neg_of_pos (hs.pos hp))

theorem eigen.peg (h : eigen P c) (hg : SecWeak.Gap P.a P.b (-P.h)) (hk : Guard P.W K)
    {p : Plane} (hp : p∈closure (inner K)) : p.1-c*p.2≤1 := by
  have he : Continuous (fun μ : ℝ=>V (-μ,c) p) := by unfold V Angle.along;fun_prop
  have hh : 0≤V (-(1:ℝ),c) p := ge_of_tendsto ((he.tendsto 1).mono_left nhdsWithin_le_nhds)
    ((h.slanted hg).mono fun _ hh=>(hh.side hk p hp).le)
  unfold V Angle.along at hh
  linarith only [hh]

def lo (P : Base) := (P.d-Real.sqrt (P.d^2+4*P.a))/2
def hi (P : Base) := (P.d+Real.sqrt (P.d^2+4*P.a))/2
def cone (P : Base) (p : Plane) := p.1-lo P*p.2≤1 ∧ p.1-hi P*p.2≤1

theorem colors (ha : 0<P.a) :
    eigen P (lo P) ∧ eigen P (hi P) ∧ lo P<0 ∧ 0<hi P ∧ lo P+hi P=P.d ∧ lo P*hi P= -P.a := by
  have he:=Real.sq_sqrt (show 0≤P.d^2+4*P.a by positivity)
  have hn:=Real.sqrt_nonneg (P.d^2+4*P.a)
  unfold eigen lo hi
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith only [he,ha,hn]

theorem coned (hg : SecWeak.Gap P.a P.b (-P.h)) (hk : Guard P.W K) {p : Plane}
    (hp : p∈closure (inner K)) : cone P p :=
  ⟨(colors hg.1).1.peg hg hk hp,(colors hg.1).2.1.peg hg hk hp⟩

theorem cone.strict {p : Plane} (h : cone P p) (hn : p≠(1,0)) (hl : lo P<c) (hh : c<hi P) :
    p.1-c*p.2<1 := by
  rcases lt_trichotomy p.2 0 with hy|hy|hy
  · linarith only [mul_lt_mul_of_neg_right hh hy,h.2]
  · rw [hy,mul_zero,sub_zero];exact (show p.1≤1 by simpa [hy] using h.1).lt_of_ne fun e=>hn (Prod.ext e hy)
  linarith only [mul_lt_mul_of_pos_right hl hy,h.1]

theorem cone.weak {p : Plane} (h : cone P p) (hl : lo P<c) (hh : c<hi P) :
    p.1-c*p.2≤1 := by
  rcases eq_or_ne p (1,0) with rfl|he
  · simp
  exact (h.strict he hl hh).le

end Chambers.Sct.Cut