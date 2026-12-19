import AscendValeDepart261
import AscendValeElevate261
import AscendValeSafe261
import AscendValeGlobal261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Bautin.Sky.Press (Gains V stroke bill inward)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}
variable {b : Bool} {f : Coeff}

theorem underground (h : Area p) (ha : Pin p m a) (hc : p.C<0) {i : ℝ} (hi : 0 < i) :
    ∀ᶠ d in 𝓝 (raise i), Proceed p a (straight d) c J := by
  have hw := gain_near h (raise_gain p hi)
  have hy : ContinuousAt (fun d : Base=>(code p,d)) (raise i) := by fun_prop
  filter_upwards [hy.eventually hw] with d hd using (straight_track h hd).proceed ha hc

theorem ground (h : Win p) (hc : p.C<0) : ∃ b q, Gate (model p) b q ∧ q.C<0 := by
  rcases initial h with ⟨b,q,hq,he⟩|⟨u,ht,⟨k⟩⟩
  · exact ⟨b,q,hq,(congrArg Prod.snd he).trans_lt hc⟩
  obtain ⟨J,i,_,hi,hh⟩ := peak_challenge k ht
  obtain ⟨a,hw,ha,hz,hu⟩ := branch (v:=code u.chart) u.range.bank u.upper u.zero u.positive
  have hv : Pin u.chart u.src a := ⟨hw,ha,hz,hu⟩
  exact (hh _ hv (underground u.range hv hc hi.1)).elim

theorem ground_total {a : Plane} (hc : a.2<0) : Total f b a :=
  ⟨fun _ h _=>index_tight h.toMark.toArea.toIndex,fun _ h he=>h.negative ((congrArg Prod.snd he).trans_lt hc)⟩

theorem Gate.low_land (h : Gate f b p) (hg : 0<Shelf.grade p) (hc : p.C<0) : Landing f b := by
  have H : Total f b (angle p) := ground_total hc
  obtain ⟨u,hu,hv,_⟩ := H.find h (h.contact (H.1 _ h rfl) hg)
  have hc' : u.C<0 := (congrArg Prod.snd hv).trans_lt hc
  rcases hu.1.ne.lt_or_gt with hq|hq
  · apply (ground_total (a:=angle u) hc').bottom hu
    intro w hw he
    have hs : w.q=u.q := congrArg Prod.fst he
    have hk := hw.1.toMark
    exact .inr (hk.toArea.negative_simple (hs.trans_lt hq) hk.zero hk.toArea.pos hk.positive)
  apply land_high hu hq
  intro a ha
  exact ground_total (ha.2.2.trans_lt (max_lt hc' (by norm_num)))

theorem Gate.lower_land (h : Gate f b p) (hc : p.C<0) : Landing f b := by
  rcases h.toMark.nonneg.eq_or_lt with he|hg
  swap;exact h.low_land ((grade_pos h.toMark).mpr hg) hc
  rcases h.toMark.strength.eq_or_lt with hl|hl
  · exact ⟨p,h,he.symm,hl.symm⟩
  obtain ⟨J,hj,hc'⟩ := h.quintic he.symm hl
  obtain ⟨a,ha⟩ := pin h.toMark
  obtain ⟨i,hi,hs⟩ := h.raises
  have ht := (straight_track h.toMark.toArea (raise_gain p hi.1)).proceed (c:=0) (J:=J) ha hc
  obtain ⟨q,hq,hg,hd⟩ := ht.high_quintic h he.symm hl hi.1 hs ha hj.2.1 (hc' a ha)
  exact hq.low_land hg (hd hc)

theorem low_attached {x : U} (hj : JoinedIn U x.val (-(model p))) (h : Win p) (hc : p.C<0) :
    ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨b,q,h,hc⟩ := ground h hc
  exact (h.lower_land hc).attached hj
end Chambers.Ascend.Basin.Vale
