import AscendBendBoost261

/-! At fixed angular data a strict decrease of just the
horizontal constant protects both occupied sides, including
when taking a limit of the initial fields. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open Ascend (Base fit)
variable {p r : Params}

theorem Flight.decreasing (u : Flight r) (h : Beyond p r) (hp : Ascend.LargerSide p) :
    ∀ᶠ v in 𝓝 (Ascend.base p), Ascend.LargerSide (fit p v) → Nonempty (Fence (fit p v)) := by
  obtain ⟨c,hc⟩ := bend_exists u h hp
  have hv : ∀ᶠ v in 𝓝 (Ascend.base p), ∀ a∈u.swept, 0<bendTest (fit p v) r c a := by
    apply u.swept_compact.eventually_forall_of_forall_eventually
    intro a ha
    have hs : Continuous (fun z : Base × Base => (z.1,c,z.2)) := by fun_prop
    exact ((bend_cont p r).comp hs).continuousAt.eventually_mem (Ioi_mem_nhds (hc a ha))
  filter_upwards [hv] with v hv hp'
  refine ⟨⟨hp',r,h.q,h.C,u,u.bend c,u.bendRate c,fun {_} h => u.bend_deriv h c,
    u.bend_bound c,u.bendRate_bound c,(u.tail_bend c).1,(u.tail_bend c).2,?_⟩⟩
  intro y hy
  apply sub_pos.mp
  rw [bend_eq (p:=fit p v) u h.q h.C c hy]
  exact mul_pos (add_pos zero_lt_one hy) (hv _ (u.sheet_mem hy))

end Chambers.Bautin.Sky

namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight Beyond)
variable {p : Params} {E : ℝ} {r : Params}

theorem WideLast.front (h : WideLast p E) (hp : LargerSide p) (hv : Beyond h.chart r) :
    ¬Nonempty (Flight r) := by
  rintro ⟨u⟩
  have hg := u.decreasing hv h.range
  obtain ⟨n,hn⟩ := (h.fields.eventually hg).exists
  exact (h.nests n).no_front_fence (h.mirror n hp) (h.beta n) (hn (h.mirror n hp))

theorem WideLast.back (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual)
    (hv : Beyond h.chart.flipped r.flipped) : ¬Nonempty (Flight r.flipped) := by
  rintro ⟨u⟩
  have hg := u.decreasing hv h.range.mirror
  have ht := (flip_cont p h.u h.range.pos).tendsto.comp h.fields
  obtain ⟨n,hn⟩ := (ht.eventually hg).exists
  exact (h.nests n).no_back_fence (h.mirror n hp) (h.beta n) (hd n) (hn (h.mirror n hp).mirror)

def dropJ (v : Base) (t : ℝ) : Base := (v.1,v.2.1,v.2.2-t)
@[simp] theorem drop_zero (v : Base) : dropJ v 0=v := by simp [dropJ]
theorem drop_cont : Continuous (fun z : Base × ℝ => dropJ z.1 z.2) := by unfold dropJ;fun_prop

theorem drop_guard (hp : LargerSide p) {t : ℝ} (ht : 0<t) :
    Beyond p (fit p (dropJ (base p) t)) ∧ Beyond p.flipped (fit p (dropJ (base p) t)).flipped := by
  have he := sub_lt_self p.j ht
  exact ⟨⟨rfl,rfl,rfl,le_rfl,he.le,.inr he⟩, Beyond.mirror rfl hp.pos rfl rfl le_rfl he.le (.inr he)⟩

theorem WideLast.drop (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual) {t : ℝ} (ht : 0<t) :
    ¬Nonempty (Flight (fit p (dropJ h.u t))) ∧ ¬Nonempty (Flight (fit p (dropJ h.u t)).flipped) := by
  obtain ⟨h₁,h₂⟩ := drop_guard h.range ht
  exact ⟨h.front hp h₁,h.back hp hd h₂⟩

theorem WideLast.drop_near (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual) (n : ℕ)
    {t : ℝ} (ht : 0<t) : ¬Nonempty (Flight (fit p (dropJ (h.v n) t))) ∧
      ¬Nonempty (Flight (fit p (dropJ (h.v n) t)).flipped) := by
  obtain ⟨h₁,h₂⟩ := drop_guard (h.mirror n hp) ht
  exact ⟨(h.nests n).recede (h.mirror n hp) (h.beta n) h₁,
    (h.nests n).protect (h.mirror n hp) (h.beta n) (hd n) h₂⟩

end Chambers.Ascend
