/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Width
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band27
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band39
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band49
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band59
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band69
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band79
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band95
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band115
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band135
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band155
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band175
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band195
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band215
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band235
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band255
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band275
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band295
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band319

/-! # Matching the checked payments to all required regions -/

public section
namespace Lieb.AllOrders
open LiebAll.PricesData

private def paymentsForWidths0To23 : List (List Checked) :=
  [[], [], [], [], [], [], [], [],
   [], [], [], [], row12, row13, row14, row15,
   row16, row17, row18, row19, row20, row21, row22, row23]

private theorem paymentsMatchWidths0To23 :
    paymentsForWidths0To23.map (List.map regionOf) = regionsForWidths0To23 := rfl

private def paymentsForWidths24To47 : List (List Checked) :=
  [row24, row25, row26, row27, row28, row29, row30, row31,
   row32, row33, row34, row35, row36, row37, row38, row39,
   row40, row41, row42, row43, row44, row45, row46, row47]

private theorem paymentsMatchWidths24To47 :
    paymentsForWidths24To47.map (List.map regionOf) = regionsForWidths24To47 := rfl

private def paymentsForWidths48To71 : List (List Checked) :=
  [row48, row49, row50, row51, row52, row53, row54, row55,
   row56, row57, row58, row59, row60, row61, row62, row63,
   row64, row65, row66, row67, row68, row69, row70, row71]

private theorem paymentsMatchWidths48To71 :
    paymentsForWidths48To71.map (List.map regionOf) = regionsForWidths48To71 := rfl

private def paymentsForWidths72To95 : List (List Checked) :=
  [row72, row73, row74, row75, row76, row77, row78, row79,
   row80, row81, row82, row83, row84, row85, row86, row87,
   row88, row89, row90, row91, row92, row93, row94, row95]

private theorem paymentsMatchWidths72To95 :
    paymentsForWidths72To95.map (List.map regionOf) = regionsForWidths72To95 := rfl

private def paymentsForWidths96To119 : List (List Checked) :=
  [row96, row97, row98, row99, row100, row101, row102, row103,
   row104, row105, row106, row107, row108, row109, row110, row111,
   row112, row113, row114, row115, row116, row117, row118, row119]

private theorem paymentsMatchWidths96To119 :
    paymentsForWidths96To119.map (List.map regionOf) = regionsForWidths96To119 := rfl

private def paymentsForWidths120To143 : List (List Checked) :=
  [row120, row121, row122, row123, row124, row125, row126, row127,
   row128, row129, row130, row131, row132, row133, row134, row135,
   row136, row137, row138, row139, row140, row141, row142, row143]

private theorem paymentsMatchWidths120To143 :
    paymentsForWidths120To143.map (List.map regionOf) = regionsForWidths120To143 := rfl

private def paymentsForWidths144To167 : List (List Checked) :=
  [row144, row145, row146, row147, row148, row149, row150, row151,
   row152, row153, row154, row155, row156, row157, row158, row159,
   row160, row161, row162, row163, row164, row165, row166, row167]

private theorem paymentsMatchWidths144To167 :
    paymentsForWidths144To167.map (List.map regionOf) = regionsForWidths144To167 := rfl

private def paymentsForWidths168To191 : List (List Checked) :=
  [row168, row169, row170, row171, row172, row173, row174, row175,
   row176, row177, row178, row179, row180, row181, row182, row183,
   row184, row185, row186, row187, row188, row189, row190, row191]

private theorem paymentsMatchWidths168To191 :
    paymentsForWidths168To191.map (List.map regionOf) = regionsForWidths168To191 := rfl

private def paymentsForWidths192To215 : List (List Checked) :=
  [row192, row193, row194, row195, row196, row197, row198, row199,
   row200, row201, row202, row203, row204, row205, row206, row207,
   row208, row209, row210, row211, row212, row213, row214, row215]

private theorem paymentsMatchWidths192To215 :
    paymentsForWidths192To215.map (List.map regionOf) = regionsForWidths192To215 := rfl

private def paymentsForWidths216To239 : List (List Checked) :=
  [row216, row217, row218, row219, row220, row221, row222, row223,
   row224, row225, row226, row227, row228, row229, row230, row231,
   row232, row233, row234, row235, row236, row237, row238, row239]

private theorem paymentsMatchWidths216To239 :
    paymentsForWidths216To239.map (List.map regionOf) = regionsForWidths216To239 := rfl

private def paymentsForWidths240To263 : List (List Checked) :=
  [row240, row241, row242, row243, row244, row245, row246, row247,
   row248, row249, row250, row251, row252, row253, row254, row255,
   row256, row257, row258, row259, row260, row261, row262, row263]

private theorem paymentsMatchWidths240To263 :
    paymentsForWidths240To263.map (List.map regionOf) = regionsForWidths240To263 := rfl

private def paymentsForWidths264To287 : List (List Checked) :=
  [row264, row265, row266, row267, row268, row269, row270, row271,
   row272, row273, row274, row275, row276, row277, row278, row279,
   row280, row281, row282, row283, row284, row285, row286, row287]

private theorem paymentsMatchWidths264To287 :
    paymentsForWidths264To287.map (List.map regionOf) = regionsForWidths264To287 := rfl

private def paymentsForWidths288To311 : List (List Checked) :=
  [row288, row289, row290, row291, row292, row293, row294, row295,
   row296, row297, row298, row299, row300, row301, row302, row303,
   row304, row305, row306, row307, row308, row309, row310, row311]

private theorem paymentsMatchWidths288To311 :
    paymentsForWidths288To311.map (List.map regionOf) = regionsForWidths288To311 := rfl

private def paymentsForWidths312To319 : List (List Checked) :=
  [row312, row313, row314, row315, row316, row317, row318, row319]

private theorem paymentsMatchWidths312To319 :
    paymentsForWidths312To319.map (List.map regionOf) = regionsForWidths312To319 := rfl

private def payments : List (List Checked) :=
  paymentsForWidths0To23 ++
    paymentsForWidths24To47 ++
    paymentsForWidths48To71 ++
    paymentsForWidths72To95 ++
    paymentsForWidths96To119 ++
    paymentsForWidths120To143 ++
    paymentsForWidths144To167 ++
    paymentsForWidths168To191 ++
    paymentsForWidths192To215 ++
    paymentsForWidths216To239 ++
    paymentsForWidths240To263 ++
    paymentsForWidths264To287 ++
    paymentsForWidths288To311 ++
    paymentsForWidths312To319

theorem payments_realized : Realized regions := by
  refine ⟨payments, ?_⟩
  simp only [payments, regions, List.map_append,
    paymentsMatchWidths0To23, paymentsMatchWidths24To47,
    paymentsMatchWidths48To71, paymentsMatchWidths72To95,
    paymentsMatchWidths96To119, paymentsMatchWidths120To143,
    paymentsMatchWidths144To167, paymentsMatchWidths168To191,
    paymentsMatchWidths192To215, paymentsMatchWidths216To239,
    paymentsMatchWidths240To263, paymentsMatchWidths264To287,
    paymentsMatchWidths288To311, paymentsMatchWidths312To319]

end Lieb.AllOrders
