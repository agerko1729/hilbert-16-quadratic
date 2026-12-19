import ZephyrWaveBlend261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
open Dike (Grid)
open Motion (col)
def Cuts (b:Grid c) (p:Params) (d:Base):=∀ℓ,ℓ=0∨ℓ=b.τ→b.fee ℓ (Stream.Rill.read p)=0→col (b.fee ℓ) d (Stream.Rill.read p)<0
theorem Cuts.near {b:Grid c} (h:Cuts b p d):∀ᶠu in 𝓝 d,Cuts b p u:=by
  have he (ℓ:ℝ) (hl:ℓ=0∨ℓ=b.τ):∀ᶠv in 𝓝 d,b.fee ℓ (Stream.Rill.read p)=0→col (b.fee ℓ) v (Stream.Rill.read p)<0:=by
    by_cases he:b.fee ℓ (Stream.Rill.read p)=0
    · have hz:Continuous (fun v=>col (b.fee ℓ) v (Stream.Rill.read p)):= (fderiv ℝ (b.fee ℓ) (Stream.Rill.read p)).continuous
      exact (hz.continuousAt.eventually_lt_const (h _ hl he)).mono fun _ hv _=>hv
    exact Eventually.of_forall (fun _ hg=>(he hg).elim)
  filter_upwards [he 0 (.inl rfl),he b.τ (.inr rfl)] with u h₁ h₂ ℓ hl
  rcases hl with rfl|rfl <;> assumption
theorem away (w:Peak p) (b:Grid c) (hq:p.q=c.q) (hC:p.C=c.C)
    (hx:Cross p m x) (hd:deriv (Δ p m) x≤0) (ht:b.T≤p.A):Solid p b.T e:=by
  apply exit_solid _ w.toSun (by simp [amount,max_eq_right (sub_nonpos.mpr ht)])
  exact fun y hy hz=>b.free w hq hC hx hd ht ⟨hy,hz⟩
theorem go_pos (a:Scene p m) (w:Peak p) (s:ℝ):0<(go a x s).1:=by
  change 0< -Stream.Rill.swing p
  rw [swing_value w.toSun,neg_pos]
  have hd:=w.tall
  unfold Slope.dry at hd
  exact div_neg_of_neg_of_pos (by linarith only [hd]) (add_pos zero_lt_one w.pos)
theorem select (a:Scene p m) (b:Grid c) (w:Peak p) (k:Shore p) (hq:p.q=c.q) (hC:p.C=c.C)
    (hx:Cross p m x) (hd:deriv (Δ p m) x=0) (hv:b.Valid p) (hg:Soft p b.T e) (he:Buffer p b.T e):
    ∃s∈Ioo 0 (Slope.price p),Cuts b p (go a x s)∧Raises p b.T e (go a x s):=by
  have hP:=cost_pos w
  have hs:Continuous (go a x):=by unfold go Dike.flow Stream.Rill.wind Slope.Ridge.pay;fun_prop
  rcases lt_or_ge p.A b.T with ht|ht
  · have hu:Raises p b.T e (go a x 0):=raises a w k hx hd he hg ht
    have hN:∀ᶠs in 𝓝 (0:ℝ),Raises p b.T e (go a x s):=hs.continuousAt.eventually (hu.near w.toSun)
    obtain ⟨s,hL,hV⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 (Slope.price p) from Ioo_mem_nhdsGT hP).and
      (hN.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨s,hL,fun ℓ hℓ h₀=>b.active w hq hC hx hd.le hv hL.1 (fun h=>(ht.not_ge h).elim) hℓ h₀,hV⟩
  have hv':Cuts b p (go a x (Slope.price p)):=fun ℓ hℓ h₀=>b.active w hq hC hx hd.le hv hP (fun _=>rfl) hℓ h₀
  have hN:∀ᶠs in 𝓝 (Slope.price p),Cuts b p (go a x s):=hs.continuousAt.eventually hv'.near
  obtain ⟨s,hL,hV⟩:=((show ∀ᶠs in 𝓝[<] (Slope.price p),s∈Ioo 0 (Slope.price p) from Ioo_mem_nhdsLT hP).and
    (hN.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,hL,hV,fun y hy hz=>((away (e:=e) w b hq hC hx hd.le ht y hy).ne' hz).elim⟩
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
