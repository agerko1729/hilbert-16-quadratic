import VaultWeak261
import WeakExterior261
import DuplexCover261

/-! Two cycles on the sink side force a nonnegative cubic coefficient.
    At most one exterior cycle can persist through the weak mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
open Chambers.Affine (sizes)
variable {u : Shape} {a b : ℝ}
def cubic (u : Shape) := Hopf.first (u.F u.start) M

theorem Shelter.mark (h : u.Shelter) : Hopf.SimpleMark (u.F u.start) M := by
  have he := h.toBase.ends h.valid
  refine ⟨he.top,he.dm,by rw [F,tm,sub_self],he.simple,he.toOval.infinity,he.free,h.weak_clean,?_⟩
  intro z hz _ ht
  exact (he.list _ hz).resolve_right (fun hn => (h.south le_rfl).ne' (hn ▸ ht))

theorem Shelter.small_count (h : u.Shelter) : (field (u.F u.start)).cycles.encard ≤ 1 := by
  let p := u.curve u.start
  have he := h.toBase.ends h.valid
  have ha := he.negative h.first.le (by rw [tm,sub_self])
  have hs : (field p.make).cycles ⊆ (field p.make).nest M := fun _ hx =>
    ⟨hx,(field_eval _ _).trans he.top,he.surrounds_only ha hx.1⟩
  have hh : Strict (Tests.chart p).field M := (Tests.spec p) ▸ h.weak_strict
  have hn := hh.subsingle he.high
  rw [←Tests.spec] at hn
  exact (encard_mono hs).trans (encard_le_one_iff_subsingleton.mpr hn)

theorem Stack.sign (h : u.Stack a) (hr : u.F a∈U) (hs : sizes (u.F a) M=(2,2)) : 0≤u.cubic := by
  by_contra! hn
  have H := h.toShelter.mark
  obtain ⟨r,hp,hl⟩ := Hopf.cubic H.zero H.trace H.positive hn.ne
  have hw : Tendsto (fun t => (u.F t,M)) (𝓝 u.start) (𝓝 (u.F u.start,M)) :=
    (u.cont.tendsto _).prodMk_nhds tendsto_const_nhds
  have hu := hw.eventually ((hl r hp).and (H.upper hp))
  obtain ⟨t,ht,hc,hk,_⟩ := ((show ∀ᶠ t in 𝓝[<] u.start,t∈Ioo a u.start from Ioo_mem_nhdsLT h.west).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  have hz := (hc (u.top t)).1 (mul_pos_of_neg_of_neg (u.north ht.2) hn)
  rw [hz,encard_empty,add_zero] at hk
  have hj := Parity.count_join (h.join hr ⟨ht.1.le,ht.2⟩)
  have he : (field (u.F a)).cycles.encard=2 := congrArg Prod.fst hs
  have hg := (hj.le.trans hk).trans h.toShelter.small_count
  rw [he] at hg
  norm_num at hg
end Chambers.Fence.Fact.Shape
