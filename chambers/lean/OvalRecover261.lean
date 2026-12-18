import OvalFactor261

/-! The factored parametrization covers every normalized rectangle. -/
open Set
noncomputable section
namespace Chambers.Fence.Fact
open Offset (Raw)
variable {p q : Raw} {n : Plane} {u : Shape} {b : ℝ}

theorem unique (h₁ : p.q=q.q) (h₂ : p.B=q.B) (h₃ : p.C=q.C) (h₄ : p.g=q.g) (h₅ : p.d=q.d)
    (ht : vel p.make M=vel q.make M) (hb : vel p.make n=vel q.make n) (hy : n.2<0) : p=q := by
  have hl := congrArg Prod.fst ht
  have hr := congrArg Prod.fst hb
  simp [M,vel,hom,Raw.make,h₁,h₂,h₃,h₅] at hl hr
  have hf : (p.e-q.e)*(1-n.2)=0 := by linarith only [hl,hr]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt (by linarith only [hy])))
  have hj : p.j=q.j := by linarith only [hl,he]
  cases p;cases q;congr

theorem Shape.positive (h : Ends (u.curve b) M u.N) (hd : 0<u.D) (y : ℝ) : u.quad y ≠ 0 := by
  intro he
  have hy : y≠0 := by rintro rfl;simp [quad] at he
  have hv : vel (u.curve b).make (-1/y,y)=0 := by
    apply Prod.ext
    · have hu := u.quartic b y hy
      rw [he,mul_zero] at hu
      exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hy)
    simp [curve,vel,hom,Raw.make,hy]
  rcases h.list _ hv with hm|hn
  · have eq : y=1 := congrArg Prod.snd hm
    have hp := h.dm
    rw [dm,←eq,he,mul_zero] at hp
    exact hp.false
  have eq : y= -1/u.D := congrArg Prod.snd hn
  have hp := h.dn
  rw [dn _ _ hd.ne',←eq,he,mul_zero] at hp
  exact hp.false

theorem Shape.recover (h : Ends (u.curve b) M u.N) (hd : 0<u.D) : u.Base ∧ b^2<u.width := by
  have hq : 0<u.q := h.lo
  have hk : u.q<1 := h.hi
  have hg := h.gap
  change b^2+4*(1-u.q)*(-u.q*u.D*u.P)<0 at hg
  have hw : b^2<u.width := by unfold width;linarith only [hg]
  have ht : 0<u.P := pos_of_mul_pos_right ((sq_nonneg b).trans_lt hw) (by positivity)
  refine ⟨⟨hq,hk,hd,?_⟩,hw⟩
  by_contra! hf
  let a := Real.sqrt (u.s^2-4*u.P)
  have he : a^2=u.s^2-4*u.P := Real.sq_sqrt (sub_nonneg.mpr hf)
  apply Shape.positive h hd ((a-u.s)/(2*u.P))
  unfold quad
  field_simp
  nlinarith only [he]

theorem recover (h : Ends p M n) :
    ∃ u : Shape, u.Base ∧ p.B^2<u.width ∧ u.N=n ∧ u.curve p.B=p := by
  have ht := congrArg Prod.snd h.top
  simp [vel,hom,M,Raw.make] at ht
  have ho : p.g=1 := by linarith only [ht]
  have hq := h.lo
  have hz := congrArg Prod.snd h.bot
  simp [vel,hom,Raw.make,ho] at hz
  have hd : 0<n.1 := by
    by_contra! he
    linarith only [hz,mul_nonneg_of_nonpos_of_nonpos he h.low.le]
  let u : Shape := ⟨p.q,n.1,1-n.1-p.d/p.q,-p.C/(p.q*n.1)⟩
  have hn : u.N=n := Prod.ext rfl ((div_eq_iff hd.ne').mpr (by linarith only [hz]))
  have he : u.curve p.B=p := by
    refine unique rfl rfl ?_ ho.symm ?_ ((u.top _).trans h.top.symm) ?_ h.low
    · dsimp [Shape.curve,u];field_simp
    · dsimp [Shape.curve,Shape.d,u];field_simp;ring
    rw [h.bot,←hn];exact u.bot _ hd.ne'
  obtain ⟨ha,hb⟩ := Shape.recover (b:=p.B) (u:=u) (by rwa [he,hn]) hd
  exact ⟨u,ha,hb,hn,he⟩

end Chambers.Fence.Fact
