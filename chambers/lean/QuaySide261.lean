import QuayUnique261
import KeelSplit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)

def Label (f:Coeff) (v:Site):=Initial v ∧ JoinedIn U f (F v)
def Settle (f:Coeff) (v:Site):=∃ᶠ w in 𝓝 v,Label f w
theorem Arrive.settle (h:Arrive f v):Settle f v:=(from_left v).frequently h
theorem Settle.close (h:Settle f v):Sct.Jump.Close f v:=h.mono fun _ h=>h.2
theorem settle (h:Sct.Jump.Close f v) (hk:Initial v):Settle f v:=
  (h.and_eventually hk.near).mono fun _ h=>⟨h.2,h.1⟩
def InitialSign (f:Coeff) (a:Site→Plane) (v:Site) (x:ℝ):=∀ᶠ z:Node in 𝓝 (x,v),
    Label f z.2 → 0<z.1 → D a z<0
theorem inside (h:Inner a v x) (k:Peak v a) (ha:0<(decode v).α) (hf:(field f).cycles.encard=1)
    (hn:¬ Follows a v x):InitialSign f a v x:=by
  have hm:∀ᶠ w:Node in 𝓝 (x,v),¬Solo a w.2 w.1:=not_frequently.mp hn
  obtain ⟨S,hS,T,hT,hu⟩:=mem_nhds_prod_iff.mp hm
  obtain ⟨l,r,hr,hs⟩:=mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨q,hq,_,hw⟩:=(show LimitRay a v x from .inr h.1.1).above k
  have ht:=lt_min hr.2 hq
  obtain ⟨y,hy,hneg⟩:=((show ∀ᶠ t in 𝓝[<] x,t∈Ioo (max l 0) x from Ioo_mem_nhdsLT
    (max_lt hr.1 h.1.1.ray.pos)).and (Strong.left k ha h)).exists
  have hb:Sct.Jump.window a v y q:=fun t hh=>hw _ ⟨((le_max_right ..).trans_lt hy.1).trans_le hh.1,hh.2⟩
  have hne:∀ᶠ w in 𝓝 v,D a (y,w)<0:=(Peak.ca k (hb _ ⟨le_rfl,(hy.2.trans hq).le⟩)).eventually_lt_const hneg
  filter_upwards [continuousAt_fst.eventually_mem (Ioo_mem_nhds hy.2 ht),continuousAt_snd.eventually hT,
    continuousAt_snd.eventually (k.window hb),continuousAt_snd.eventually hne,continuousAt_snd.eventually k.place] with z hz hT hw ht hg hl _
  by_contra! hp
  obtain ⟨s,h⟩:=(hg hl.1.toShore).linked ((hg hl.1.toShore).tr_neg hl.1.active) hl.2 hf
  have hc:Sct.Jump.window a z.2 y z.1:=fun _ he=>hw _ ⟨he.1,he.2.trans ((hz.2.trans_le (min_le_right ..)).le)⟩
  obtain ⟨u,hu',he,_⟩:=One.Stable.find_cross true (f:=scalar a z.2) hz.1
    (fun _ hi=>((hc _ hi).regular h.frame.eval).1.sub analyticAt_id) ⟨ht.le,hp⟩
  have hi:=h.only _ ⟨h.frame.eval,h.frame.height,hc _ hu',sub_eq_zero.mp he⟩
  rw [hi] at hu'
  have hh:s∈S:=hs ⟨((le_max_left ..).trans_lt hy.1).trans_le hu'.1,hu'.2.trans_lt (hz.2.trans_le (min_le_left ..))⟩
  exact hu (show (s,z.2)∈S×ˢT from ⟨hh,hT⟩) h

theorem Follows.clear (h:Follows a v x) (k:Peak v a) (hi:Hit a v x):¬circuit (F v):=by
  intro hn
  obtain ⟨c,p,hp⟩:=panel k hn
  exact excludes k p hp (.inr hi) h
theorem Follows.right (h:Follows a v x) (k:Peak v a) (ha:0<(decode v).α) (hi:Hit a v x):∀ᶠ t in 𝓝[>] x,0<D a (t,v):=by
  obtain ⟨q,hq,_,hw⟩:=(show LimitRay a v x from .inr hi).above k
  filter_upwards [Ioo_mem_nhdsGT hq,(Strong.isolated k ha hi).filter_mono (nhdsGT_le_nhdsNE _)] with t ht he
  exact h.pos (.inr hi) k ht.1 (fun _ h=>hw _ ⟨h.1,h.2.trans ht.2.le⟩) he

def Side (f:Coeff) (v w:Site):=w=v ∨ Label f w
theorem side (h:Inner a v x) (k:Peak v a) (ha:0<(decode v).α) (hf:(field f).cycles.encard=1)
    (hn:¬Follows a v x) (hs:Settle f v):
    ∀ᶠ z:Node in 𝓝 (x,v),Side f v z.2→D a z≤0:=by
  have hg:=inside h k ha hf hn
  obtain ⟨S,hS,T,hT,hu⟩:=mem_nhds_prod_iff.mp hg
  filter_upwards [hg,continuousAt_fst.eventually_const_lt h.1.1.ray.pos,continuousAt_fst.eventually hS,
    (k.at_hit h.1.1).eventually_analyticAt] with z hz hp hzi he hj
  rcases hj with e|hl
  swap;exact (hz hl hp).le
  rcases z with ⟨y,w⟩
  change w=v at e
  subst w
  by_contra! hh
  have ht:ContinuousAt (fun u=>D a (y,u)) v:=he.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨u,hj,hw,hp'⟩:=(hs.and_eventually ((show ∀ᶠ w in 𝓝 v,w∈T from hT).and (ht.eventually_const_lt hh))).exists
  exact hp'.asymm (hu (show (y,u)∈S×ˢT from ⟨hzi,hw⟩) hj hp)

end Chambers.Quay
