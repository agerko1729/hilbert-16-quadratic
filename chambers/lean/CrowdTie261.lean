import CrowdSecant261

/-! At simultaneous vanishing the clockwise secant parameters
are in the canonical algebraic bands. Transport of the detuned
paths applies also to a path arriving from a different chart. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Dual.Tied (point wall touches)
open Offset (Raw)
variable {p q : Raw} {m n a b : Plane} {x : TraceWall.S}

structure Tie (p : Raw) (m n : Plane) : Prop extends Both p m n where
  top_zero : tr p.make m=0
  bot_zero : tr p.make n=0

theorem Tie.opp (h : Tie p m n) : Tie (Fence.opp p) (-n) (-m) :=
  ⟨h.toBoth.opp,by simp [h.bot_zero],by simp [h.top_zero]⟩

theorem Tie.anchor (h : Tie p m n) : ∃t>0,∃x∈ChamberDoublePlane.canonical,
    JoinedIn wall (clock t (p.make,m,n)) (point x) := by
  obtain ⟨t,a,b,c,M,ht,ha,hb,hc,hm,hp,k⟩ := sec_weak h.toBoth.toOval h.top.zero h.top.det h.hiY
    h.bot.zero h.bot.det h.loY h.top_zero
  rw [h.bot_zero,mul_zero] at k
  change Pushes M (flipY m) (Dual.F a b c) (fast p t) at k
  have hw := clock_mem h.toBoth.point ht
  change TraceWall.Wall (fast p t) (flipY m) (flipY n) 1 (-1) at hw
  have hv := hw.push k.inverse
  have hg : (a,b,c)∈ChamberDoublePlane.canonical := Dual.Tied.conditions.mpr
    ⟨ha,mul_neg_of_neg_of_pos hb (by linarith only [ha,hc h.bot_zero.le]),hv.infinity,hv.simple⟩
  have hi := Dual.Tied.good hg
  change TraceWall.Wall (Dual.F a b c) 0 (1,0) 1 (-1) at hi
  have he := hi.path k hm
  rw [act_zero,zero_add,hp] at he
  exact ⟨t,ht,(a,b,c),hg,he.symm⟩

def Access (x : TraceWall.S) := ∃p m n,Tie p m n ∧ JoinedIn wall x (p.make,m,n)

theorem Tie.access (h : Tie p m n) : Access (p.make,m,n) :=
  ⟨p,m,n,h,JoinedIn.refl h.toBoth.point⟩
theorem Access.trans {y : TraceWall.S} (h : Access y) (hp : JoinedIn wall x y) : Access x := by
  obtain ⟨p,m,n,h,ht⟩ := h
  exact ⟨p,m,n,h,hp.trans ht⟩
theorem Access.flip (h : Access (p.make,m,n)) : Access ((opp p).make,-n,-m) := by
  obtain ⟨q,a,b,h,ht⟩ := h
  have hv := joined_antipode ht
  rw [neg_neg,antipode_eq,antipode_eq] at hv
  exact ⟨_,_,_,h.opp,hv⟩
theorem Access.unflip (h : Access ((opp p).make,-n,-m)) : Access (p.make,m,n) := by
  simpa only [opp_opp,neg_neg] using h.flip

theorem Access.finish (h : Access x) (hu : x.1∈U) : touches (reflect x.1) := by
  obtain ⟨q,a,b,h,h'⟩ := h
  obtain ⟨t,ht,u,hu',hv⟩ := h.anchor
  exact ⟨u,hu',clock t x,joined_scale ((reflect_U _).mpr hu) ht,(joined_clock h' ht).trans hv⟩

theorem wedge_cover (h : ∀p m n,Both p m n → tr p.make m=0 → Access (p.make,m,n))
    {x : Dual.Fields 1} (hl : leadingTag x=2) (hv : (Zeros.saddles x).ncard≠0) :
    ConnectedComponents.mk x∈Dual.Tied.subset 1 := by
  obtain ⟨p,m,n,hp⟩ := charted hl hv
  obtain ⟨q,hq,ha,hj⟩ := hp.both.touch
  have he : Access (q.make,m,n) := by
    rcases ha with hm|hn
    · exact h _ _ _ hq hm
    exact (h _ _ _ hq.opp (by simp [hn])).unflip
  obtain ⟨z,hz,hs⟩ := (he.trans hj).finish hp.regular
  exact ⟨x,⟨z,hz,hs.prepend hp.joined⟩,rfl⟩
end Chambers.Fence.Crowd
