import SkiesAshSilent261
import ExteriorGerm261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

open Trine Chambers.Affine
variable {m n:Plane} {g:Coeff} {w:Data} {i:ℕ}
abbrev Side (i:ℕ):=Hopf.side (-1) i
abbrev Label:=Coeff×Plane
def tag (p:Params):Label:=(model p,vertex p)
def reaches (i:ℕ) (f:Coeff) (z:Label):=z∈Side i∧JoinedIn U f (out z.1)
def holds (i:ℕ) (f:Coeff) (z:Label):=z∈closure {x|reaches i f x}
theorem Port.arrives (h:Port f m g n) (hu:(f,m)∈Hopf.side 1 i):reaches i f (g,n):=by
  have hm:0<tr f m:=by simpa using hu.1.2
  refine ⟨⟨⟨h.zero hu.1.1,?_⟩,h.push.regular.mpr ((scale_U h.time.ne f).mpr hu.2.1),h.sizes_same.symm.trans hu.2.2⟩,h.path hu.2.1⟩
  change 0<tr g n*(-1)
  rw [h.trace_eq];exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h.time hm) neg_one_lt_zero
theorem side_join {z y:Label} (h:JoinedIn (Side i) z y):JoinedIn U (out z.1) (out y.1):=by
  apply out_join
  exact (h.map continuous_fst.continuousOn).mono (by rintro _ ⟨x,hx,rfl⟩;exact hx.2.1)
theorem holds.near {z:Label} (h:holds i f z) (ht:PathGerm (Side i) z):
    ∀ᶠx in 𝓝 z,x∈Side i→JoinedIn U f (out x.1):=by
  obtain ⟨V,hV,hg⟩:=ht.2 univ univ_mem
  obtain ⟨w,hw,hu,hf⟩:=mem_closure_iff_nhds.mp h V hV
  filter_upwards [hV] with x hx hy
  exact hf.trans (side_join ((hg _ ⟨hu,hw⟩ _ ⟨hy,hx⟩).mono inter_subset_left))
theorem holds.next {z:Label} (h:holds i f z) (ht:PathGerm (Side i) z):
    ∀ᶠx in 𝓝 z,x∈closure (Side i)→holds i f x:=by
  filter_upwards [eventually_eventually_nhds.mpr (h.near ht)] with x hx hs
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨w,⟨hw,hk⟩,hj⟩:=mem_closure_iff_nhds.mp hs _ (inter_mem hW hx)
  exact ⟨w,hw,hj,hk hj⟩
theorem holds.transport {F:ℝ→Label} {T:ℝ} (he:0≤T) (h:holds i f (F 0))
    (ht:∀t∈Icc 0 T,ContinuousAt F t∧PathGerm (Side i) (F t)):holds i f (F T):=by
  apply Duets.forever (Q:=fun t=>holds i f (F t)) h _ _ T ⟨he,le_rfl⟩
  · intro t hT hv
    obtain ⟨hc,hg⟩:=ht t hT
    filter_upwards [hc.eventually (hv.next hg)] with s hs he
    exact hs (ht s he).2.1
  intro t hT hv
  apply isClosed_closure.mem_of_tendsto ((ht t (Ioc_subset_Icc_self hT)).1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t)))
  filter_upwards [Ioo_mem_nhdsLT hT.1] with s hs using hv _ (Ioo_subset_Ico_self hs)
theorem tag_ct {z:Patch} (h:Sun (form z)):ContinuousAt (fun z:Patch=>tag (form z)) z:=by
  have hb:1+2*z.1.1≠0:=h.bank.ne'
  simp only [tag,model,vertex,Params.t,Basin.form];fun_prop (disch:=positivity)
end Chambers.Skies.Median.Haven.Ash