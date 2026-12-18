import SkiesTie261

/-! All simultaneous trace zeros in this chart are connected.
The positive gap above the maximum of two lower bounds is
an independent coordinate. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Skies
variable {w u : Data} {a b t : ℝ}

theorem Tie.wall (h : w.Tie) (ha : a≠0) (hb : b≠0) : w.target∈TraceWall.locus a b := by
  obtain ⟨hr,hd,he⟩ := h
  have ht : w.U₂ w.v=0 := by rw [balance,he,hd,sub_self]
  have hl := hr.weak_west hd
  have hp := hr.after_gate (hr.left_needs hl).1.le
  exact hr.wall hp (hr.no_circuit hp (fun _ _=>hl) (fun _ _=>hr.weak_east ht)) ha hb
    (by rw [hd,mul_zero]) (by rw [ht,mul_zero])

theorem Roots.skew_arc (h : w.Roots) (ht : 0≤t)
    (hr : ∀x∈Icc (0:ℝ) t,(w.skew x).target∈TraceWall.locus a b) :
    JoinedIn (TraceWall.locus a b) w.target (w.skew t).target := by
  have hs (x : ℝ) : Smooth w.skew x := by constructor <;> unfold skew <;> fun_prop
  simpa only [skew_zero] using arc ht (fun x _=>hs x) (fun x _=>h.turn x) hr

theorem Roots.reaches_tie (h : w.Roots) (hl : w.Left) (hr : w.Right) :
    ∃u,u.Tie ∧ w.DualPath u := by
  let t := min (-w.d) (w.U₂ w.v)
  have ht : 0≤t := le_min (neg_nonneg.mpr (h.left_needs hl).2) (h.right_needs hr).2
  have ha := min_le_left (-w.d) (w.U₂ w.v)
  have hb := min_le_right (-w.d) (w.U₂ w.v)
  have hs {x : ℝ} (hx : x∈Icc 0 t) : (w.skew x).Left ∧ (w.skew x).Right :=
    ⟨h.skew_left hl hx.1 (by linarith only [hx.2.trans ha]),h.skew_right hr hx.1 (hx.2.trans hb)⟩
  have hj := h.skew_arc ht (fun x hx=>(h.turn x).dual_wall (hs hx).1 (hs hx).2)
  have hk := hs (show t∈Icc 0 t from ⟨ht,le_rfl⟩)
  have he : ∃u,u.Tie ∧ (w.skew t).DualPath u := by
    rcases min_choice (-w.d) (w.U₂ w.v) with he|he
    · apply (h.turn t).tie_east _ hk.2
      change w.d+t=0
      rw [show t= -w.d from he,add_neg_cancel]
    apply (h.turn t).tie_west _ hk.1
    change (w.skew t).U₂ w.v=0
    rw [skew_rate,show t=w.U₂ w.v from he,sub_self]
  obtain ⟨u,hu,hu'⟩ := he
  exact ⟨u,hu,hj.trans hu'⟩

def gapBal (w : Data) := w.v-max 0 (w.B-w.shiftBal)
def hub (k B C g : ℝ) : Data :=
  let s := k*(B+C)/(k+1)
  let t := g+max 0 (B-s)
  ⟨k,t+s,B,C,t,0⟩

theorem Tie.eqA (h : w.Tie) : w.v+w.shiftBal=w.A := by
  have ha := h.2.2
  rw [h.1.factBal,mul_eq_zero] at ha
  exact sub_eq_zero.mp (ha.resolve_left h.1.posBal.ne')
theorem Tie.posG (h : w.Tie) : 0<w.gapBal :=
  sub_pos.mpr (max_lt h.1.v (by linarith only [h.eqA,h.1.hA]))
theorem Tie.hub_id (h : w.Tie) : hub w.k w.B w.C w.gapBal=w := by
  unfold hub gapBal
  change (⟨w.k,w.v-max 0 (w.B-w.shiftBal)+max 0 (w.B-w.shiftBal)+w.shiftBal,w.B,w.C,
    w.v-max 0 (w.B-w.shiftBal)+max 0 (w.B-w.shiftBal),0⟩ : Data)=w
  rw [sub_add_cancel,h.eqA,←h.2.1]
theorem hub_tie {k B C g : ℝ} (hk : 1<k) (hb : C<B) (hc : 0<C) (hg : 0<g) :
    (hub k B C g).Tie := by
  let s := k*(B+C)/(k+1)
  have ht : 0<g+max 0 (B-s) := add_pos_of_pos_of_nonneg hg (le_max_left _ _)
  have hi : B<g+max 0 (B-s)+s := by linarith only [hg,le_max_right (0:ℝ) (B-s)]
  have hr : (hub k B C g).Roots := ⟨hk,hi,hb,hc,ht⟩
  exact ⟨hr,rfl,by rw [hr.factBal,show (hub k B C g).v+(hub k B C g).shiftBal=(hub k B C g).A from rfl,
    sub_self,mul_zero]⟩

def hubMix (x y t : ℝ) := (1-t)*x+t*y
def hubLine (w u : Data) (t : ℝ) :=
  hub (hubMix w.k u.k t) (hubMix w.B u.B t) (hubMix w.C u.C t) (hubMix w.gapBal u.gapBal t)

theorem Tie.join (h : w.Tie) (g : u.Tie) (ha : a≠0) (hb : b≠0) :
    JoinedIn (TraceWall.locus a b) w.target u.target := by
  have hs (t : ℝ) (ht : t∈Icc 0 1) : (hubLine w u t).Tie := by
    refine hub_tie ?_ ?_ (Drift.Good.mix h.1.hC g.1.hC ht) (Drift.Good.mix h.posG g.posG ht)
    · unfold hubMix
      linarith only [Drift.Good.mix (sub_pos.mpr h.1.k) (sub_pos.mpr g.1.k) ht]
    unfold hubMix
    linarith only [Drift.Good.mix (sub_pos.mpr h.1.hB) (sub_pos.mpr g.1.hB) ht]
  have hm (t : ℝ) (ht : t∈Icc 0 1) : Smooth (hubLine w u) t := by
    have hk : hubMix w.k u.k t+1≠0 := (hs _ ht).1.hk.ne'
    unfold hubMix at hk
    constructor <;> dsimp [hubLine,hub,hubMix] <;> fun_prop (disch := assumption)
  simpa [hubLine,hubMix,h.hub_id,g.hub_id] using arc zero_le_one hm (fun x hx=>(hs x hx).1)
    (fun x hx=>(hs x hx).wall ha hb)

theorem Roots.dual_join (h : w.Roots) (g : u.Roots) (hl : w.Left) (hr : w.Right) (gl : u.Left) (gr : u.Right)
    (hw : w.f∈U) (hu : u.f∈U) : JoinedIn U w.f u.f := by
  obtain ⟨x,hx,hx'⟩ := h.reaches_tie hl hr
  obtain ⟨y,hy,hy'⟩ := g.reaches_tie gl gr
  exact TraceWall.joins (hx'.trans ((hx.join hy (by norm_num) one_ne_zero).trans hy'.symm)) hw hu

end Chambers.Trine.Data