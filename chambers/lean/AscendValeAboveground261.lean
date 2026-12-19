import AscendValeGround261
import AscendCounts261
import AscendBasinSeptic261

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

def HighPeak := ∀ (p : Params) (u : Peak p (footing p)) (k : u.Hold),
  p.q<0 → 0<p.C → u.chart.field.trace u.src<0 → ∀ J i, Down u.chart u.src k.c J → i∈Ioo (0:ℝ) 1 →
    ∀ a,Pin u.chart u.src a → ∀ᶠ d in 𝓝 (raise i), Outer u.chart a (straight d) k.c J
def HighFirst := ∀ (f : Coeff) (b : Bool) (p : Params), Selected f b p → 0<p.C → 0<Shelf.grade p →
  ∀ c J i, Cross p (vertex p) c → deriv (δ p (vertex p)) c<0 → Down p (vertex p) c J → i∈Ioo (0:ℝ) 1 →
    ∀ a,Pin p (vertex p) a → Outer p a (steering (wind p i)) c J
def HighSecond := ∀ (f : Coeff) (b : Bool) (p : Params), Gate f b p → 0<p.C →
  Hopf.first (model p) (vertex p)=0 → 5<Focused.strength p →
    ∀ J i, Down p (vertex p) 0 J → i∈Ioo (0:ℝ) 1 →
      ∀ a,Pin p (vertex p) a → Outer p a (straight (raise i)) 0 J

theorem HighPeak.enter (h : HighPeak) (hw : Win p) (hc : 0<p.C) :
    ∃ b q, Gate (model p) b q := by
  rcases hw.2.1.ne.lt_or_gt with hq|hq
  swap
  · obtain ⟨b,q,hq,_⟩ := indefinite_dock hw hq hc
    exact ⟨b,q,hq⟩
  rcases initial hw with ⟨b,q,hq,_⟩|⟨u,ht,⟨k⟩⟩
  · exact ⟨b,q,hq⟩
  obtain ⟨J,i,hJ,hi,hh⟩ := peak_challenge k ht
  obtain ⟨a,hw,ha,hz,hu⟩ := branch (v:=code u.chart) u.range.bank u.upper u.zero u.positive
  have hv : Pin u.chart u.src a := ⟨hw,ha,hz,hu⟩
  exact (hh _ hv ((h _ u k hq hc ht J i hJ hi a hv).mono fun _ hi=>hi.proceed)).elim

theorem HighFirst.fold (ho : HighFirst) (h : Selected f b p) : Fold f b p := by
  rcases h.1.force.lt_or_gt with hc|hc
  · exact h.negative hc
  by_contra hn
  obtain ⟨c,J,_,hu,hf,hj,_,_,he⟩ := h.challenge hn
  obtain ⟨a,ha⟩ := pin h.1.toMark
  obtain ⟨i,hi,hs⟩ := h.1.raises
  have hg := h.2.1.grows h.1.toMark
  have ht := tangent h.1.toMark i
  have hv := (ho _ _ _ h hc hg c J i hu hf hj hi a ha).proceed
  exact h.stuck held (Ioo_subset_Ico_self hi) (hv.ordinary h.1.toMark hg ha hj.2.1 (he a ha).1 ht (hs.raised h.1.toMark hi.1 hg))

theorem HighFirst.total (h : HighFirst) (u : Plane) : Total f b u :=
  ⟨fun _ h _=>index_tight h.toMark.toArea.toIndex,fun _ hh _=>h.fold hh⟩

theorem HighSecond.land (hs : HighSecond) (ho : HighFirst) (h : Gate f b p) : Landing f b := by
  rcases h.force.lt_or_gt with hc|hc
  · exact h.lower_land hc
  rcases h.toMark.nonneg.eq_or_lt with he|hg
  swap;exact lands h ((grade_pos h.toMark).mpr hg) ho.total
  rcases h.toMark.strength.eq_or_lt with hl|hl
  · exact ⟨p,h,he.symm,hl.symm⟩
  obtain ⟨J,hj,hc'⟩ := h.quintic he.symm hl
  obtain ⟨a,ha⟩ := pin h.toMark
  obtain ⟨i,hi,hb⟩ := h.raises
  have ht := (hs _ _ _ h hc he.symm hl J i hj hi _ ha).proceed
  obtain ⟨q,hq,hg⟩ := ht.quintic h he.symm hl hi.1 hb ha hj.2.1 (hc' a ha)
  exact lands hq hg ho.total

theorem entire (hp : HighPeak) (ho : HighFirst) (hs : HighSecond) : Reaches 3 := by
  intro x m hz ha hn
  by_contra hh
  obtain ⟨p,hj,h,_⟩ := Basin.obstruction hz ha hn hh
  rcases h.2.1.force.lt_or_gt with hc|hc
  · exact hh (low_attached hj h hc)
  obtain ⟨b,q,h⟩ := hp.enter h hc
  exact hh ((hs.land ho h).attached hj)

end Chambers.Ascend.Basin.Vale
