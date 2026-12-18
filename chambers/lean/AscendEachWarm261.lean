import AscendEachClose261
import AscendEachSlide261

/-! In the chart of unequal saddle ratios, a signed sink
    cannot support a single orbit opposite an occupied nest. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
open Chambers.Affine
variable {p : Params} {m : Plane}

theorem warm (h : Data (2,1) p m) : 0<p.field.trace m := by
  have ht : p.field.trace m≠0 := by
    rw [trace]
    apply occupied_trace h.live
    change m∈(field (model p)).marks
    rw [model_field];exact h.mark
  refine (lt_or_gt_of_ne ht).resolve_left ?_
  intro hc
  obtain ⟨b,hb⟩ := h.profile
  have hd := h.cold hb hc
  have hv := h.asCold hc hb
  have hm := hv.upper hd h.mark h.high
  obtain ⟨z,hz,hy⟩ := h.back
  obtain ⟨G,hG⟩ := h.mark
  obtain ⟨s⟩ := (FourCycles.Saddle.regular_nest h.toLargerSide.hp h.high).flight G hG
  have hw := coldReach hv hd s (hv.ceiling hm hc.le hz hy)
  have he : Escapes p := ⟨m,hm,solo h hc⟩
  obtain ⟨v,a,ha⟩ := hw.banks hd s (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hh := (hw.pitch hd).joined
  have h₀ : (move p 1).R (move p 1).A=0 :=
    neg_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (add_pos zero_lt_one h.pos).ne')
  exact no_outward ha h₀ (arrival ha (closure_left zero_lt_one (fun x hx => out_all hw hd s he hx))).1

theorem exchange_join (h : LargerSide p) (hu : model p∈U) : JoinedIn U (-model p) (model p.flipped) := by
  have hrot := Bautin.Sky.exchange_push h.hp
  have hm : 0<Affine.determinant (Bautin.Sky.exchange p) := by
    have hh := div_neg_of_neg_of_pos (show (-1:ℝ)<0 by norm_num) h.pos
    simpa [Bautin.Sky.exchange,Affine.determinant,wedge] using mul_pos_of_neg_of_neg hh hh
  have he := joined_scale ((neg_U _).mpr hu) (one_div_pos.mpr h.pos)
  rw [smul_neg,←neg_smul,←neg_div] at he
  exact he.trans (hrot.joined hm he.target_mem)

theorem swap (h : Data (2,1) p m) : ∃z,Data (2,1) p.flipped z := by
  obtain ⟨a,ho,hne⟩ := second h.size (by norm_num)
  have hm : occupied (model p) m := by unfold occupied;rw [model_field];exact h.mark
  have hn : sizes (model p) a=(2,1) := by
    have he := counts hm ho hne
    rw [h.size] at he
    have ht : (1:ℕ∞)+1=1+(sizes (model p) a).2 := (by norm_num : (1:ℕ∞)+1=2) |>.trans he
    have ha : (1:ℕ∞)≠⊤ := by simp
    have hv : (sizes (model p) m).1=2 := congrArg Prod.fst h.size
    exact Prod.ext hv (le_antisymm
      ((ENat.add_le_add_iff_left ha).mp ht.ge) ((ENat.add_le_add_iff_left ha).mp ht.le))
  have ht := opposite hm ho hne
  simp [jac,model] at ht
  have ha : a.2<0 := neg_of_mul_neg_right ht h.high.le
  let z := act (Bautin.Sky.exchange p) a+0
  have hz : 0<z.2 := by
    simpa [z,Bautin.Sky.exchange,act] using
      mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (show (-1:ℝ)<0 by norm_num) h.pos) ha
  have hu := (exchange_join h.toLargerSide h.live).target_mem
  have he := (sizes_scale (show -1/p.A≠0 by simp [h.pos.ne']) (model p) a).trans
    ((Bautin.Sky.exchange_push h.toLargerSide.hp).sizes_eq a)
  exact ⟨z,data h.toLargerSide.mirror hz hu (he.symm.trans hn) (by norm_num) (by norm_num)⟩

end Chambers.Ascend.Duets.OneEach